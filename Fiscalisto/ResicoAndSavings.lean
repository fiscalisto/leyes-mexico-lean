import Fiscalisto.Isr2026

/-!
# Fiscalisto.ResicoAndSavings — RESICO Cliffs (2026 & 2027), Art. 151 Caps & Prepaid Conservation

Mirrors:
- `src/lib/isr-tables.ts` (`resicoPfMonthly`, `resicoPfAnnual`, `resicoPfCap`, `agapesExempt`)
- `src/lib/tax-savings/regimes.ts` (`computeResicoPfAnnualIsr`, Art. 151 personal-deduction caps,
  Art. 113-E disqualifications)
- `src/lib/prepaid-shares.ts` (`prepaidShares` — NIF C-5 exact centavo conservation proof)
-/

namespace Fiscalisto.ResicoAndSavings

open Fiscalisto.Isr2026

/-! ### 1. RESICO PF Monthly (Art. 113-E) & Annual (Art. 113-F) -/

/-- RESICO PF annual cap in centavos: `$3,500,000` (≤ 2026) or `$5,000,000` (≥ 2027, DOF 13-11-2026). -/
def resicoPfCap (year : Nat) : Centavos :=
  if year ≥ 2027 then 500000000 else 350000000

/-- RESICO PF AGAPES exemption in centavos: `$900,000` (≤ 2026) or `$1,000,000` (≥ 2027). -/
def agapesExempt (year : Nat) : Centavos :=
  if year ≥ 2027 then 100000000 else 90000000

/-- RESICO PF monthly flat rate in basis points (Art. 113-E). -/
def resicoMonthlyRateBps (income : Centavos) : Nat :=
  if income ≤ 2500000  then 100
  else if income ≤ 5000000  then 110
  else if income ≤ 8333333  then 150
  else if income ≤ 20833333 then 200
  else 250

/-- RESICO PF monthly ISR (exact half-up centavos). -/
def resicoMonthlyIsr (income : Centavos) : Centavos :=
  (income * resicoMonthlyRateBps income + 5000) / 10000

/-- RESICO PF annual flat rate in basis points (Art. 113-F). -/
def resicoAnnualRateBps (income : Centavos) : Nat :=
  if income ≤ 30000000  then 100
  else if income ≤ 60000000  then 110
  else if income ≤ 100000000 then 150
  else if income ≤ 250000000 then 200
  else 250

/-- RESICO PF annual ISR on cobrado income (honoring AGAPES exemption). -/
def resicoAnnualIsr (year : Nat) (income : Centavos) (agapes : Bool := false) : Centavos :=
  let base := if agapes then income - agapesExempt year else income
  if base == 0 then 0 else (base * resicoAnnualRateBps base + 5000) / 10000

/-- **All 4 RESICO PF Monthly Cliffs (Art. 113-E):**
    Because RESICO applies the higher flat rate retroactively to the *entire* month's income,
    crossing ANY tier by `$0.01` creates an instant tax jump:
    - `$25,000.00 → $25,000.01`: `+$25.00` tax
    - `$50,000.00 → $50,000.01`: `+$200.00` tax
    - `$83,333.33 → $83,333.34`: `+$416.67` tax
    - `$208,333.33 → $208,333.34`: `+$1,041.66` tax -/
theorem resico_monthly_all_four_cliffs :
    resicoMonthlyIsr 2500001  - resicoMonthlyIsr 2500000  = 2500 ∧
    resicoMonthlyIsr 5000001  - resicoMonthlyIsr 5000000  = 20000 ∧
    resicoMonthlyIsr 8333334  - resicoMonthlyIsr 8333333  = 41667 ∧
    resicoMonthlyIsr 20833334 - resicoMonthlyIsr 20833333 = 104166 := by
  decide

/-- **All 4 RESICO PF Annual Tier Cliffs (Art. 113-F):**
    - `$300k → $300k.01`: `+$300.00` tax
    - `$600k → $600k.01`: `+$2,400.00` tax
    - `$1.0M → $1.0M.01`: `+$5,000.00` tax
    - `$2.5M → $2.5M.01`: **`+$12,500.00` tax for `$0.01` of extra income!** -/
theorem resico_annual_all_four_tier_cliffs :
    resicoAnnualIsr 2026 30000001  - resicoAnnualIsr 2026 30000000  = 30000 ∧
    resicoAnnualIsr 2026 60000001  - resicoAnnualIsr 2026 60000000  = 240000 ∧
    resicoAnnualIsr 2026 100000001 - resicoAnnualIsr 2026 100000000 = 500000 ∧
    resicoAnnualIsr 2026 250000001 - resicoAnnualIsr 2026 250000000 = 1250000 := by
  decide

/-- **The RESICO Ejection Cliff (2026 — `$3,500,000.00 → $3,500,000.01`):**
    Earning `$0.01` over the 2026 cap ejects a taxpayer (with 0 deductions) from RESICO
    (`$87,500.00` ISR) into Art. 152 Actividad Empresarial (`$1,055,243.12` ISR) —
    a **`+$967,743.12 MXN` tax cliff for ONE CENTAVO!** -/
theorem resico_ejection_cliff_2026 :
    resicoAnnualIsr 2026 350000000 = 8750000 ∧
    annualIsr2026 350000001 = 105524312 ∧
    annualIsr2026 350000001 - resicoAnnualIsr 2026 350000000 = 96774312 := by
  decide

/-- **The RESICO Ejection Cliff (2027 — `$5,000,000.00 → $5,000,000.01`, DOF 13-11-2026):**
    Even with the 2027 cap increase to `$5M`, earning `$0.01` over ejects into Art. 152
    (`$125,000.00 → $1,565,243.12` using 2026 tariff) — a **`+$1,440,243.12 MXN` cliff**! -/
theorem resico_ejection_cliff_2027 :
    resicoAnnualIsr 2027 500000000 = 12500000 ∧
    annualIsr2026 500000001 = 156524312 ∧
    annualIsr2026 500000001 - resicoAnnualIsr 2027 500000000 = 144024312 := by
  decide

/-- Helper: RESICO annual rate is always ≤ 250 bps (2.5%). -/
private theorem resicoAnnualRateBps_le_250 (x : Nat) : resicoAnnualRateBps x ≤ 250 := by
  unfold resicoAnnualRateBps
  split; · omega
  split; · omega
  split; · omega
  split <;> omega

/-- Universal bound: RESICO PF ISR is ALWAYS ≤ 2.5% of gross income (rounded). -/
theorem resico_annual_le_two_point_five_pct (year : Nat) (income : Nat) (agapes : Bool) :
    resicoAnnualIsr year income agapes ≤ (income * 250 + 5000) / 10000 := by
  unfold resicoAnnualIsr
  dsimp only
  have hBaseLe : (if agapes = true then income - agapesExempt year else income) ≤ income := by
    cases agapes <;> simp
  generalize (if agapes = true then income - agapesExempt year else income) = base at hBaseLe ⊢
  split
  · omega
  · have hRate : resicoAnnualRateBps base ≤ 250 := resicoAnnualRateBps_le_250 base
    have hMul : base * resicoAnnualRateBps base ≤ income * 250 :=
      Nat.mul_le_mul hBaseLe hRate
    omega

/-! ### 2. Tax-Savings Safeguards (LISR Art. 151 & Art. 113-E) -/

/-- LISR Art. 151 global personal-deduction cap: `min(5 × UMA_anual, 15% × combinedIncome)`. -/
def personalCap151 (combinedIncome umaAnual : Centavos) : Centavos :=
  Nat.min (5 * umaAnual) ((combinedIncome * 1500 + 5000) / 10000)

/-- Applied global Art. 151 deductions. -/
def appliedPersonal151 (combinedIncome umaAnual used : Centavos) : Centavos :=
  Nat.min used (personalCap151 combinedIncome umaAnual)

/-- Universal safeguard: applied Art. 151 deductions NEVER exceed 5 UMAs, 15% of income, or actual spend. -/
theorem art151_global_cap_sound (combinedIncome umaAnual used : Centavos) :
    appliedPersonal151 combinedIncome umaAnual used ≤ 5 * umaAnual ∧
    appliedPersonal151 combinedIncome umaAnual used ≤ (combinedIncome * 1500 + 5000) / 10000 ∧
    appliedPersonal151 combinedIncome umaAnual used ≤ used := by
  unfold appliedPersonal151 personalCap151
  refine ⟨?_, ?_, Nat.min_le_left _ _⟩
  · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)

/-- Taxpayer profile for RESICO PF eligibility (mirrors `src/lib/tax-savings/regimes.ts`). -/
structure PfProfile where
  year : Nat
  isPersonaFisica : Bool
  combinedAnnualIncome : Centavos
  isShareholderOfPm : Bool
  hasRefipre : Bool
  hasIncompatibleRegime : Bool
  deriving Repr, DecidableEq

/-- Statutory disqualifications under LISR Art. 113-E. -/
def isResicoIneligible (p : PfProfile) : Prop :=
  p.isPersonaFisica = false ∨
  p.combinedAnnualIncome > resicoPfCap p.year ∨
  p.isShareholderOfPm = true ∨
  p.hasRefipre = true ∨
  p.hasIncompatibleRegime = true

/-- Fiscalisto's recommendation gate: may recommend switching to RESICO PF. -/
def mayRecommendResico (p : PfProfile) : Bool :=
  p.isPersonaFisica &&
  decide (p.combinedAnnualIncome ≤ resicoPfCap p.year) &&
  !p.isShareholderOfPm &&
  !p.hasRefipre &&
  !p.hasIncompatibleRegime

/-- **Universal Tax-Savings Safeguard:**
    NO ineligible taxpayer (PM, shareholder, REFIPRE, incompatible regime, or over-cap) can EVER
    be recommended RESICO PF by Fiscalisto's savings engine. -/
theorem resico_ineligible_never_recommended (p : PfProfile) :
    isResicoIneligible p → mayRecommendResico p = false := by
  intro h
  unfold mayRecommendResico
  rcases h with h1 | h2 | h3 | h4 | h5
  · simp [h1]
  · have hF : decide (p.combinedAnnualIncome ≤ resicoPfCap p.year) = false := by
      simp [Nat.not_le.mpr h2]
    simp [hF]
  · simp [h3]
  · simp [h4]
  · simp [h5]

/-! ### 3. Prepaid Expense Shares Conservation (`src/lib/prepaid-shares.ts`, NIF C-5) -/

/-- Exact centavo version of `prepaidShares` loop in `src/lib/prepaid-shares.ts:70-81`. -/
def prepaidLoop (each : Centavos) : Nat → Centavos → List Centavos
  | 0, _ => []
  | 1, left => [left]
  | n + 2, left =>
    let share := Nat.min each left
    share :: prepaidLoop each (n + 1) (left - share)

/-- Exact centavo `prepaidShares(amount, months)` (half-up per-month share, last takes remainder). -/
def prepaidShares (amount : Centavos) (months : Nat) : List Centavos :=
  if months == 0 then []
  else
    let each := (amount + months / 2) / months
    prepaidLoop each months amount

/-- Exact sum of a list of centavos. -/
def sumList : List Centavos → Centavos
  | [] => 0
  | x :: xs => x + sumList xs

/-- Helper induction: `prepaidLoop` ALWAYS conserves exact `left` for every `k ≥ 1`. -/
theorem prepaidLoop_sum (each : Nat) :
    ∀ (k : Nat) (left : Nat), k ≥ 1 → sumList (prepaidLoop each k left) = left
  | 0, _, h => by omega
  | 1, left, _ => by simp [prepaidLoop, sumList]
  | k + 2, left, _ => by
    simp only [prepaidLoop, sumList]
    have ih := prepaidLoop_sum each (k + 1) (left - Nat.min each left) (by omega)
    rw [ih]
    have hLe : Nat.min each left ≤ left := Nat.min_le_right _ _
    omega

/-- Helper induction: `prepaidLoop` ALWAYS produces exact length `k`. -/
theorem prepaidLoop_length (each : Nat) :
    ∀ (k : Nat) (left : Nat), (prepaidLoop each k left).length = k
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, left => by
    simp only [prepaidLoop, List.length]
    rw [prepaidLoop_length each (k + 1) (left - Nat.min each left)]

/-- **Universal Centavo Conservation Theorem (`src/lib/prepaid-shares.ts`):**
    For EVERY `amount : Nat` and EVERY `months ≥ 1`, `prepaidShares amount months`:
    1. returns exactly `months` non-negative shares (never flips sign, e.g., `$0.10 / 12`), and
    2. sums to the EXACT original `amount` with zero rounding drift! -/
theorem prepaidShares_conserves_every_cent (amount : Nat) (months : Nat) (hm : months ≥ 1) :
    (prepaidShares amount months).length = months ∧
    sumList (prepaidShares amount months) = amount := by
  unfold prepaidShares
  have hNe : (months == 0) = false := by
    cases months with
    | zero => omega
    | succ _ => rfl
  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  exact ⟨prepaidLoop_length _ months amount, prepaidLoop_sum _ months amount hm⟩

end Fiscalisto.ResicoAndSavings
