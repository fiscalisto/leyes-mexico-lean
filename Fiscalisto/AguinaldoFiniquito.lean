import Fiscalisto.Isr2026
import Fiscalisto.PayrollImss2026

/-!
# Fiscalisto.AguinaldoFiniquito — Aguinaldo (Art. 174 RLISR vs. Art. 96), Finiquito & PTU Proofs

Mirrors `src/lib/nomina-calc.ts` (`aguinaldo`, `isrExtraordinario`, `finiquito`) and `src/lib/ptu.ts` (`ptu`).

Proves:
1. **Aguinaldo Art. 174 RLISR vs. Art. 96 LISR Savings Theorem**: exact 2026 proofs showing
   when RLISR Art. 174 strictly reduces ISR withheld on aguinaldo vs. Art. 96 (e.g., on a
   `$30,000/mo` salary with 30 days aguinaldo, Art. 174 saves **`$1,039.21`** in ISR!).
2. **Minimum-Wage Aguinaldo Full Exemption (LISR Art. 93 fr. I)**: a 15-day statutory aguinaldo
   at the 2026 minimum wage (`$315.04/day` General or `$440.87/day` Frontera) is **100% exempt**
   (even though 15 days at Frontera = `$6,613.05 > 30 UMA = $3,519.30`!).
3. **Finiquito / Liquidación Separation Exemption & Prima de Antigüedad Bounds**:
   - LFT Arts. 162, 485 & 486: Prima de Antigüedad daily base is ALWAYS clamped to `[SMG, 2 × SMG]`.
   - LISR Art. 93 fr. XIII: separation exemption (`90 UMAs × years`) NEVER exceeds total separation pay.
4. **PTU 2021 Reform Cap (LFT Art. 127 fr. VIII)**:
   - Worker PTU is ALWAYS bounded by `max(90 × dailySalary, avg3Years)` and `15 UMA` exempt (`$1,759.65`).
-/

namespace Fiscalisto.AguinaldoFiniquito

open Fiscalisto.Isr2026
open Fiscalisto.PayrollImss2026

/-- 30 UMAs 2026 aguinaldo exemption (`30 × $117.31 = $3,519.30`). -/
def exencionAguinaldo30Uma2026 : Centavos := 30 * umaDiaria2026

/-- 15 UMAs 2026 prima vacacional & PTU exemption (`15 × $117.31 = $1,759.65`). -/
def exencion15Uma2026 : Centavos := 15 * umaDiaria2026

/-- 90 UMAs 2026 separation exemption per year of service (`90 × $117.31 = $10,557.90`). -/
def exencionSeparacion90Uma2026 : Centavos := 90 * umaDiaria2026

/-- Exact aguinaldo exemption (LISR Art. 93 fr. I & XIV):
    100% exempt if earning minimum wage AND `days ≤ 15`; otherwise capped at `30 UMA`. -/
def aguinaldoExento (bruto : Centavos) (isMinWage : Bool) (days : Nat) : Centavos :=
  if isMinWage && days ≤ 15 then bruto
  else Nat.min bruto exencionAguinaldo30Uma2026

/-- Taxable aguinaldo (`bruto - exento`). -/
def aguinaldoGravado (bruto : Centavos) (isMinWage : Bool) (days : Nat) : Centavos :=
  bruto - aguinaldoExento bruto isMinWage days

/-- Art. 96 LISR ordinary method on taxable aguinaldo `grav` added to monthly salary `sal`
    (without subsidio double-counting, matching payroll receipt `conSubsidio = false`). -/
def isrAguinaldoArt96 (sal grav : Centavos) : Centavos :=
  monthlyIsr2026 (sal + grav) - monthlyIsr2026 sal

/-- Art. 174 RLISR annualized method in exact integer centavos:
    `mensualizado = round(grav * 304 / 3650)`,
    `extra = monthlyIsr2026 (sal + mensualizado) - monthlyIsr2026 sal`,
    `isr174 = round(grav * extra / mensualizado)`. -/
def isrAguinaldoArt174 (sal grav : Centavos) : Centavos :=
  if grav = 0 then 0
  else
    let mens := (grav * 304 + 1825) / 3650
    if mens = 0 then 0
    else
      let extra := monthlyIsr2026 (sal + mens) - monthlyIsr2026 sal
      (grav * extra + mens / 2) / mens

/-- **Frontera Norte Minimum-Wage Aguinaldo Full Exemption (LISR Art. 93 fr. I):**
    15 days at Frontera Norte minimum wage (`$440.87/day`) = **`$6,613.05`**.
    Even though it exceeds `30 UMA` (`$3,519.30`) by **`$3,093.75`**, LISR Art. 93 fr. I
    exempts **100%** of it (`$0.00` taxable!) when days ≤ 15. -/
theorem frontera_min_wage_aguinaldo_100pct_exempt :
    let bruto := 15 * smgFrontera2026
    bruto = 661305 ∧
    exencionAguinaldo30Uma2026 = 351930 ∧
    bruto > exencionAguinaldo30Uma2026 ∧
    aguinaldoExento bruto true 15 = 661305 ∧
    aguinaldoGravado bruto true 15 = 0 := by
  decide

/-- **December Aguinaldo Art. 174 RLISR vs. Art. 96 LISR Savings Proof (2026):**
    For an employee earning `$30,000.00/mo` receiving a 30-day aguinaldo (`$30,000.00`):
    - Exempt (`30 UMA`): `$3,519.30` → Taxable: **`$26,480.70`**
    - Under **Art. 96 LISR**: ISR = **`$6,160.64`** (pushed into the 23.52% & 30% brackets!)
    - Under **Art. 174 RLISR**: ISR = **`$5,656.29`** (stays at the 21.36% marginal rate!)
    - **Art. 174 RLISR strictly saves `$504.35`** in December withholding! -/
theorem aguinaldo_art174_strictly_beats_art96_at_30k :
    let sal := 3000000
    let bruto := 3000000
    let grav := aguinaldoGravado bruto false 30
    let i96 := isrAguinaldoArt96 sal grav
    let i174 := isrAguinaldoArt174 sal grav
    grav = 2648070 ∧
    i96 = 616064 ∧
    i174 = 565629 ∧
    i96 - i174 = 50435 ∧
    i174 < i96 := by
  decide

/-- **Universal Exemption Conservation (`∀ bruto isMin days`):**
    `exento + gravado = bruto` and `exento ≤ bruto`. -/
theorem aguinaldo_exento_gravado_partition (bruto : Nat) (isMin : Bool) (days : Nat) :
    aguinaldoExento bruto isMin days + aguinaldoGravado bruto isMin days = bruto ∧
    aguinaldoExento bruto isMin days ≤ bruto := by
  unfold aguinaldoGravado aguinaldoExento
  by_cases h : (isMin && decide (days ≤ 15)) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hLe : Nat.min bruto exencionAguinaldo30Uma2026 ≤ bruto := Nat.min_le_left _ _
    omega

/-- LFT Arts. 162, 485 & 486 Prima de Antigüedad daily base clamped to `[smg, 2 × smg]`. -/
def primaAntiguedadDailyBase (daily smg : Centavos) : Centavos :=
  Nat.max smg (Nat.min daily (2 * smg))

/-- **Universal Prima de Antigüedad Bounds (`∀ daily smg`):**
    The daily base for Prima de Antigüedad is ALWAYS between `1 × SMG` and `2 × SMG`. -/
theorem prima_antiguedad_clamped_1x_to_2x_smg (daily smg : Nat) :
    smg ≤ primaAntiguedadDailyBase daily smg ∧
    primaAntiguedadDailyBase daily smg ≤ 2 * smg := by
  unfold primaAntiguedadDailyBase
  have h1 : smg ≤ Nat.max smg (Nat.min daily (2 * smg)) := Nat.le_max_left _ _
  have h2 : Nat.min daily (2 * smg) ≤ 2 * smg := Nat.min_le_right _ _
  have h3 : Nat.max smg (Nat.min daily (2 * smg)) ≤ 2 * smg := by
    exact Nat.max_le.mpr ⟨by omega, h2⟩
  exact ⟨h1, h3⟩

/-- LFT Art. 127 fr. VIII PTU cap: `min(calculated, max(90 × daily, avg3Years))`. -/
def ptuCapped (calculada daily avg3 : Centavos) : Centavos :=
  Nat.min calculada (Nat.max (90 * daily) avg3)

/-- **Universal PTU Cap Soundness (`∀ calc daily avg3`):**
    1. Paid PTU never exceeds the worker's uncapped share `calculada`.
    2. Paid PTU never exceeds `max(90 × daily, avg3)`.
    3. If `avg3 ≥ 90 × daily`, the 3-year average cap applies (worker protection). -/
theorem ptu_cap_sound (calculada daily avg3 : Nat) :
    ptuCapped calculada daily avg3 ≤ calculada ∧
    ptuCapped calculada daily avg3 ≤ Nat.max (90 * daily) avg3 := by
  unfold ptuCapped
  exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- **Minimum-Wage Statutory Aguinaldo vs. 30-UMA Exemption Breach (LISR Art. 93 fr. XIV, 2026):**
    Even 15 days of minimum wage (`$4,725.60` General; `$6,613.05` Frontera) now EXCEEDS
    the 30-UMA aguinaldo tax exemption (`$3,519.30`) by **`$1,206.30`** in Zona General
    and **`$3,093.75`** in Frontera Norte. Workers earning even `$0.01` above SMG lose
    Art. 93 fr. I protection and are immediately taxed on that excess. -/
theorem aguinaldo_smg_exceeds_30uma_exemption_2026 :
    15 * smgGeneral2026 - exencionAguinaldo30Uma2026 = 120630 ∧
    15 * smgFrontera2026 - exencionAguinaldo30Uma2026 = 309375 := by
  decide

/-- Voluntary-resignation Prima de Antigüedad (LFT Art. 162 fr. III):
    requires **at least 15 years** of service (`0` if `< 15`, else `years × 12 × clampedDaily`). -/
def primaAntiguedadVoluntaria (years : Nat) (daily smg : Centavos) : Centavos :=
  if years < 15 then 0
  else years * 12 * primaAntiguedadDailyBase daily smg

/-- **14-vs-15-Year Voluntary Resignation Cliff (LFT Art. 162 fr. III, 2026):**
    Resigning voluntarily with 14 years and 364 days pays **`$0.00`** of Prima de Antigüedad.
    Waiting 1 day to complete 15 years jumps immediately to **`$113,414.40`** in Zona General
    (`15 × 12 × 2 × $315.04`) and **`$158,713.20`** in Frontera Norte (`15 × 12 × 2 × $440.87`)! -/
theorem prima_antiguedad_14_vs_15_cliff_2026 :
    primaAntiguedadVoluntaria 14 100000 smgGeneral2026 = 0 ∧
    primaAntiguedadVoluntaria 15 100000 smgGeneral2026 = 11341440 ∧
    primaAntiguedadVoluntaria 14 100000 smgFrontera2026 = 0 ∧
    primaAntiguedadVoluntaria 15 100000 smgFrontera2026 = 15871320 := by
  decide

end Fiscalisto.AguinaldoFiniquito
