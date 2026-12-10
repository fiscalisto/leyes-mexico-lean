import Fiscalisto.Isr2026

/-!
# Fiscalisto.PayrollImss2026 — Full 2026 Monthly Net Payroll (ISR + Subsidio + IMSS + Salario Mínimo)

Mirrors `src/lib/nomina-calc.ts` (`sueldoNeto` for `periodo = "mensual"`, `dias = 30.4`,
`UMA_DIARIA = $117.31`, `SALARIO_MINIMO = { general: $315.04, frontera: $440.87 }`,
Year-1 integration factor `1.0493`, LSS Art. 36 & LISR Art. 96 minimum-wage exemption).

Proves exact net-pay cliffs when crossing BOTH the General and Border-Zone minimum wages
by `$0.01/day`, plus the combined IMSS + Subsidio dead zone.
-/

namespace Fiscalisto.PayrollImss2026

open Fiscalisto.Isr2026

/-- UMA diaria 2026 (INEGI, DOF 9-1-2026, in force 1 Feb 2026): `$117.31` = `11731` centavos. -/
def umaDiaria2026 : Centavos := 11731

/-- Salario mínimo general 2026 (CONASAMI): `$315.04/day`. -/
def smgGeneral2026 : Centavos := 31504

/-- Salario mínimo Zona Libre de la Frontera Norte 2026: `$440.87/day`. -/
def smgFrontera2026 : Centavos := 44087

/-- Year-1 LFT integration factor `(365 + 15 + 12 * 0.25) / 365 = 1.0493` in 1e-4 units. -/
def factorYear1 : Nat := 10493

/-- Monthly gross from daily salary (in centavos) over SAT's `30.4` days (`304 / 10`), half-up. -/
def monthlyGross304 (dailyCents : Centavos) : Centavos :=
  (dailyCents * 304 + 5) / 10

/-- Daily SBC (Salario Base de Cotización) in centavos, capped at 25 UMAs (`$2,932.75/day`). -/
def dailySbc (dailyCents : Centavos) (factor1e4 : Nat := factorYear1) : Centavos :=
  let raw := (dailyCents * factor1e4 + 5000) / 10000
  Nat.min raw (25 * umaDiaria2026)

/-- Total worker IMSS quota over 30.4 days in exact centavos:
    - Base rate across 4 branches (`0.25% + 0.375% + 0.625% + 1.125% = 2.375%` = `2375 / 100000`)
    - Excess above 3 UMAs (`0.400%` = `400 / 100000`)
    - Exempt (`0`) when earning the minimum wage (LSS Art. 36). -/
def imssObrero304 (dailyCents : Centavos) (isMinWage : Bool) (factor1e4 : Nat := factorYear1) : Centavos :=
  if isMinWage then 0
  else
    let sbc := dailySbc dailyCents factor1e4
    let threeUma := 3 * umaDiaria2026
    let excess := sbc - threeUma
    -- Multiply by 30.4 = 304/10 and rates in 1/100000 → denominator 1,000,000, half-up (+500,000)
    let baseQuota := (sbc * 2375 * 304 + 500000) / 1000000
    let excQuota  := (excess * 400 * 304 + 500000) / 1000000
    baseQuota + excQuota

/-- Full monthly net payroll (30.4d) for a worker with daily salary `dailyCents` in zone `minWage`. -/
def fullMonthlyNet (dailyCents : Centavos) (minWage : Centavos) (factor1e4 : Nat := factorYear1) : Centavos :=
  let gross := monthlyGross304 dailyCents
  let isMin := dailyCents ≤ minWage
  if isMin then gross
  else
    let isr := netIsr gross
    let imss := imssObrero304 dailyCents false factor1e4
    gross - isr - imss

/-! ### Universal Safety Bounds -/

/-- SBC is ALWAYS capped at 25 UMAs (`$2,932.75/day`) for every daily salary and factor. -/
theorem sbc_capped_at_25_umas (dailyCents factor1e4 : Nat) :
    dailySbc dailyCents factor1e4 ≤ 25 * umaDiaria2026 := by
  unfold dailySbc
  exact Nat.min_le_right _ _

/-- Worker IMSS quota over 30.4 days is bounded above by `25 * uma * 30.4 * 2.775%` (`≤ $2,475/mo`). -/
theorem imss_bounded (dailyCents : Nat) (isMin : Bool) (factor1e4 : Nat) :
    imssObrero304 dailyCents isMin factor1e4 ≤ 247500 := by
  unfold imssObrero304
  cases isMin
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hSbc : dailySbc dailyCents factor1e4 ≤ 25 * umaDiaria2026 := sbc_capped_at_25_umas _ _
    unfold umaDiaria2026 at hSbc ⊢
    omega
  · simp

/-- Net payroll never exceeds gross payroll. -/
theorem full_net_le_gross (dailyCents minWage factor1e4 : Nat) :
    fullMonthlyNet dailyCents minWage factor1e4 ≤ monthlyGross304 dailyCents := by
  unfold fullMonthlyNet
  dsimp only
  split <;> omega

/-! ### Proven Minimum-Wage Cliffs (LSS Art. 36 + LISR Art. 96) -/

/-- **General Zone Minimum-Wage Cliff (2026):**
    At `$315.04/day` (`$9,577.22/mo`), ISR = `$0` and IMSS = `$0` (LSS Art. 36 + LISR Art. 96).
    Raising by `$0.01/day` to `$315.05/day` (`$9,577.52/mo`) turns on BOTH ISR and IMSS,
    **dropping monthly net pay by `-$385.78 MXN`** (`$9,577.22 → $9,191.44`) and creating a
    **`$445.66/mo` dead zone** until `$329.70/day` (`$10,022.88/mo`). -/
theorem min_wage_cliff_general_2026 :
    fullMonthlyNet 31504 smgGeneral2026 = 957722 ∧
    fullMonthlyNet 31505 smgGeneral2026 = 919144 ∧
    fullMonthlyNet 31504 smgGeneral2026 - fullMonthlyNet 31505 smgGeneral2026 = 38578 ∧
    fullMonthlyNet 32969 smgGeneral2026 < fullMonthlyNet 31504 smgGeneral2026 ∧
    fullMonthlyNet 32970 smgGeneral2026 ≥ fullMonthlyNet 31504 smgGeneral2026 := by
  decide

/-- **Border Zone (ZLFN) Minimum-Wage Cliff (2026) — 3× BIGGER THAN THE SUBSIDIO CLIFF:**
    Because the Border Zone minimum wage (`$440.87/day` = `$13,402.45/mo`) is ALREADY above the
    `$11,492.66` Subsidio cap, raising a border minimum-wage worker by `$0.01/day` (`$440.88/day`)
    turns on FULL unsubsidized ISR PLUS IMSS, **slashing monthly net pay by `-$1,487.61 MXN`**
    (`$13,402.45 → $11,914.84`, an **11.1% pay cut**) and creating a **`$1,849.23/mo` (+13.8%)
    dead zone** until `$501.70/day` (`$15,251.68/mo`)! -/
theorem min_wage_cliff_frontera_2026 :
    fullMonthlyNet 44087 smgFrontera2026 = 1340245 ∧
    fullMonthlyNet 44088 smgFrontera2026 = 1191484 ∧
    fullMonthlyNet 44087 smgFrontera2026 - fullMonthlyNet 44088 smgFrontera2026 = 148761 ∧
    fullMonthlyNet 50169 smgFrontera2026 < fullMonthlyNet 44087 smgFrontera2026 ∧
    fullMonthlyNet 50170 smgFrontera2026 ≥ fullMonthlyNet 44087 smgFrontera2026 := by
  decide

/-- **General Zone Subsidio Cliff WITH IMSS (2026):**
    At `$378.04/day` (`$11,492.42/mo` ≤ `$11,492.66`), the worker keeps the `$535.65` subsidio.
    At `$378.05/day` (`$11,492.72/mo` > `$11,492.66`), subsidio drops to `$0` — **slashing net pay
    by `-$535.39 MXN`** (`$10,844.84 → $10,309.45`). -/
theorem subsidio_cliff_with_imss_daily_2026 :
    monthlyGross304 37804 ≤ subsidioTope2026 ∧
    monthlyGross304 37805 > subsidioTope2026 ∧
    fullMonthlyNet 37804 smgGeneral2026 = 1084484 ∧
    fullMonthlyNet 37805 smgGeneral2026 = 1030945 ∧
    fullMonthlyNet 37804 smgGeneral2026 - fullMonthlyNet 37805 smgGeneral2026 = 53539 := by
  decide

end Fiscalisto.PayrollImss2026
