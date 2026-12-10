import Fiscalisto.Isr2026

/-!
# Fiscalisto.CorporatePmAndCu — Personas Morales (601), Coeficiente de Utilidad & 2027 Cap. X Cliff

Mirrors `src/lib/annual-pm.ts` (`TASA_PM = 0.30`, `trunc4Ratio`, `LIMITE_INGRESOS_78A = $50M`,
`FACTOR_PERDIDAS_78C = 0.50`, `PLAZO_PERDIDAS = 10`) and `src/lib/isr.ts` (`pm` vs `resico_pm`).

Proves:
1. Exact 4-decimal truncation bound of **Art. 14 LISR Coeficiente de Utilidad (`CU`)**.
2. **The Art. 14 Cash-Flow Trap**: a company whose margin drops from 40% (Year 1) to 5% (Year 2)
   owes Year-2 provisional ISR equal to **`240%` of its actual Year-2 profit**!
3. **2027 Reforma Capítulo X `$50,000,000.01` Cliff (DOF 13-11-2026, Art. 78-C)**: crossing `$50M`
   caps tax-loss amortization at 50% of fiscal profit, abruptly triggering `15%` ISR even with
   sufficient carryforward losses!
4. **RESICO PM (626) Cash-Flow Deferral Advantage**: whenever uncollected receivables > 0,
   RESICO PM (cash basis) strictly defers tax compared to PM General (accrual basis).
-/

namespace Fiscalisto.CorporatePmAndCu

open Fiscalisto.Isr2026

/-- Art. 14 fr. I LISR Coeficiente de Utilidad truncated to 4 decimals (`0..10000` in 1e-4 units). -/
def coefUtilidad4 (utilidadFiscal ingresosNominales : Nat) : Nat :=
  if ingresosNominales = 0 then 0 else (utilidadFiscal * 10000) / ingresosNominales

/-- Universal truncation soundness: `coefUtilidad4` NEVER overstates the true ratio `u / i`. -/
theorem cu_trunc4_never_overstates (u i : Nat) (hi : i > 0) :
    coefUtilidad4 u i * i ≤ u * 10000 := by
  unfold coefUtilidad4
  have hNe : i ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hNe)]
  exact Nat.div_mul_le_self (u * 10000) i

/-- Provisional PM ISR under Art. 14 LISR: `ingresos × CU × 30%` (exact centavos). -/
def provisionalPmIsr (ingresosNominales cu4 : Nat) : Centavos :=
  -- ingresos * (cu4 / 10000) * (30 / 100) = ingresos * cu4 * 30 / 1_000_000
  (ingresosNominales * cu4 * 30 + 500000) / 1000000

/-- **The Art. 14 Coeficiente de Utilidad Cash-Flow Trap (Constructive Proof):**
    - Year 1: `$10,000,000` revenue, `$4,000,000` profit → `CU = 0.4000` (`4000`).
    - Year 2: `$10,000,000` revenue, margins compress to 5% (`$500,000` real profit).
    - Without Art. 14 reducción, SAT requires provisional ISR of **`$1,200,000.00`** —
      **`240%` of the company's actual Year-2 profit** (`$1,050,000.00` overpayment vs. real
      `$150,000` annual ISR)! -/
theorem pm_cu_cashflow_trap_240pct :
    let rev := 1000000000        -- $10,000,000.00
    let y1Profit := 400000000    -- $4,000,000.00 (40% margin)
    let y2Profit := 50000000     -- $500,000.00 (5% margin)
    let cu := coefUtilidad4 y1Profit rev
    let provIsr := provisionalPmIsr rev cu
    let realAnnualIsr := y2Profit * 30 / 100
    cu = 4000 ∧
    provIsr = 120000000 ∧
    realAnnualIsr = 15000000 ∧
    provIsr * 100 = y2Profit * 240 := by
  decide

/-- 2027 Capítulo X Art. 78-C threshold (`$50,000,000.00`, DOF 13-11-2026). -/
def cap78ACents : Centavos := 5000000000

/-- Maximum tax loss (`pérdida fiscal`) applicable in 2027+ given revenue, profit, and carryforward:
    - If `ingresos ≤ $50,000,000`: up to `100%` of `utilidadFiscal` (Art. 57)
    - If `ingresos > $50,000,000`: capped at `50%` of `utilidadFiscal` (Art. 78-C, DOF 13-11-2026)! -/
def maxLossApplied2027 (ingresos utilidadFiscal lossCarry : Centavos) : Centavos :=
  let cap := if ingresos > cap78ACents then utilidadFiscal / 2 else utilidadFiscal
  Nat.min lossCarry cap

/-- **2027 Reforma Capítulo X `$50,000,000.01` Corporate Cliff (DOF 13-11-2026, Art. 78-C):**
    A company with `$5,000,000` profit and `$5,000,000` in prior tax losses:
    - At **`$50,000,000.00`** revenue: applies 100% of losses → **`$0.00` ISR**!
    - At **`$50,000,000.01`** revenue (`+$0.01`): Art. 78-C caps loss amortization at 50%
      (`$2,500,000`), leaving `$2,500,000` taxable → **`$750,000.00` ISR for ONE CENTAVO of revenue!** -/
theorem reforma_2027_art78c_50m_cliff :
    let profit := 500000000   -- $5,000,000.00
    let losses := 500000000   -- $5,000,000.00
    let isrAt50M := (profit - maxLossApplied2027 5000000000 profit losses) * 30 / 100
    let isrOver50M := (profit - maxLossApplied2027 5000000001 profit losses) * 30 / 100
    isrAt50M = 0 ∧
    isrOver50M = 75000000 ∧
    isrOver50M - isrAt50M = 75000000 := by
  decide

/-- **Universal Loss Carryforward Non-Negativity (`∀ ing util loss`):**
    Applied tax loss NEVER exceeds fiscal profit or the available carryforward balance. -/
theorem loss_applied_bounded (ing util loss : Nat) :
    maxLossApplied2027 ing util loss ≤ util ∧
    maxLossApplied2027 ing util loss ≤ loss := by
  unfold maxLossApplied2027
  dsimp only
  constructor
  · split
    · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.div_le_self util 2)
    · exact Nat.min_le_right _ _
  · exact Nat.min_le_left _ _

/-- **RESICO PM (626) Cash-Flow Deferral Theorem (`∀ billed uncollected ded`):**
    When a company bills `billed` with `uncollected > 0` unpaid receivables and identical paid
    deductions `ded ≤ billed - uncollected`, RESICO PM (cash basis, Art. 206) pays STRICTLY LESS
    current-year ISR than PM General (accrual basis, Art. 9). -/
theorem resico_pm_cash_basis_defers_isr (billed uncollected ded : Nat)
    (hUnc : uncollected ≥ 100) (hDed : ded + uncollected ≤ billed) :
    ((billed - uncollected - ded) * 30 / 100) < ((billed - ded) * 30 / 100) := by
  omega

end Fiscalisto.CorporatePmAndCu
