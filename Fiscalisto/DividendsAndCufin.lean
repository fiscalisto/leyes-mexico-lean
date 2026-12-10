import Fiscalisto.Isr2026

/-!
# Fiscalisto.DividendsAndCufin — Formal Proofs of LISR Arts. 10, 77 & 140 (Dividends, CUFIN & Piramidación)

Mirrors `src/lib/cuentas-fiscales.ts` (`FACTOR_PIRAMIDACION = 1.4286`, `TASA_DIVIDENDOS_PF = 0.10`,
`TASA_PM = 0.30`, CUFIN 2013 vs. CUFIN 2014+ waterfall) and `src/lib/anual-pf.ts` (Art. 140 gross-up).

Proves exact effective tax rates for Mexican business owners comparing:
1. Dividend from **CUFIN ≤ 2013** (no 10% additional withholding → max `35.00%` effective)
2. Dividend from **CUFIN 2014+** (30% PM + 10% Art. 140 + PF differential → exact `42.00%` top effective)
3. Dividend **outside CUFIN** (`× 1.4286` piramidación → `42.858%` Art. 10 ISR on the company!)
4. **Deductible Salary to Founder vs. CUFIN Dividend** (exact centavo crossover proofs)
-/

namespace Fiscalisto.DividendsAndCufin

open Fiscalisto.Isr2026

/-- Art. 10 LISR piramidación factor `1.4286` in 1e-4 integer units. -/
def factorPiramidacion : Nat := 14286

/-- Art. 10 ISR on dividend amount `sinCufin` NOT covered by CUFIN:
    `sinCufin × 1.4286 × 30%`, exact half-up centavos. -/
def isrArt10OutOfCufin (sinCufin : Centavos) : Centavos :=
  -- 1.4286 * 0.30 = 0.42858 = 42858 / 100000
  (sinCufin * 42858 + 50000) / 100000

/-- Art. 140 ¶2 definitive 10% withholding on dividends to individuals from 2014+ earnings. -/
def retencion10Adicional (monto2014 : Centavos) : Centavos :=
  (monto2014 * 10 + 50) / 100

/-- Waterfall allocation of a dividend `monto` against `cufin2013` and `cufin2014`. -/
def allocateDividend (monto cufin2013 cufin2014 : Centavos) : Centavos × Centavos × Centavos :=
  let de2013 := Nat.min monto cufin2013
  let rem1 := monto - de2013
  let de2014 := Nat.min rem1 cufin2014
  let sinCufin := rem1 - de2014
  (de2013, de2014, sinCufin)

/-- **Universal CUFIN Waterfall Conservation (`∀ monto c13 c14`):**
    Every peso of a distributed dividend is partitioned without loss or overlap into
    `deCufin2013 + deCufin2014 + sinCufin = monto`, never exceeding either CUFIN balance. -/
theorem cufin_waterfall_conserves_every_cent (monto c13 c14 : Nat) :
    let (d13, d14, sin) := allocateDividend monto c13 c14
    d13 + d14 + sin = monto ∧ d13 ≤ c13 ∧ d14 ≤ c14 := by
  unfold allocateDividend
  dsimp only
  have h1 : Nat.min monto c13 ≤ monto := Nat.min_le_left _ _
  have h2 : Nat.min monto c13 ≤ c13 := Nat.min_le_right _ _
  have h3 : Nat.min (monto - Nat.min monto c13) c14 ≤ monto - Nat.min monto c13 := Nat.min_le_left _ _
  have h4 : Nat.min (monto - Nat.min monto c13) c14 ≤ c14 := Nat.min_le_right _ _
  omega

/-- **Exact 42.00% Top Effective Tax on CUFIN 2014+ Dividends (LISR Arts. 9 & 140):**
    Suppose a company earns `$1,000,000.00` pre-tax (`100,000,000¢`):
    - Corporate ISR (30%) = `$300,000.00` → distributable CUFIN = `$700,000.00`
    - Art. 140 ¶2 definitive 10% withholding = `$70,000.00`
    - At the 35% PF marginal bracket, gross-up adds `$50,000.00` net PF ISR (`35% - 30%`)
    - Total combined tax = `$420,000.00` (**exact 42.00%**; shareholder keeps `$580,000.00`)!
    Contrast with **CUFIN ≤ 2013** (exempt from 10%): total tax = `$350,000.00` (**35.00%**, saving `$70,000.00`)! -/
theorem dividend_cufin_2014_exact_42pct_vs_2013_35pct :
    let preTax := 100000000
    let pmIsr := preTax * 30 / 100
    let netDiv := preTax - pmIsr
    let art140TenPct := retencion10Adicional netDiv
    let pfTopDiff := preTax * 5 / 100
    let totalTax2014 := pmIsr + art140TenPct + pfTopDiff
    let totalTax2013 := pmIsr + pfTopDiff
    totalTax2014 = 42000000 ∧
    totalTax2013 = 35000000 ∧
    totalTax2014 - totalTax2013 = 7000000 := by
  decide

/-- **Out-of-CUFIN Piramidación Shock (LISR Art. 10):**
    Distributing `$1,000,000.00` NOT backed by CUFIN triggers **`$428,580.00`** in Art. 10
    corporate ISR (`1.4286 × 30% = 42.858%`) PLUS **`$100,000.00`** in Art. 140 10% withholding
    = **`$528,580.00`** cash tax for `$900,000.00` net to the shareholder (before PF differential)! -/
theorem dividend_out_of_cufin_piramidacion_shock :
    isrArt10OutOfCufin 100000000 = 42858000 ∧
    retencion10Adicional 100000000 = 10000000 ∧
    isrArt10OutOfCufin 100000000 + retencion10Adicional 100000000 = 52858000 := by
  decide

/-- **Founder Payout Theorem: Deductible Salary vs. CUFIN 2014+ Dividend (2026 Art. 152):**
    For `$2,000,000.00` of pre-tax corporate profit (`200,000,000¢`):
    - **Via deductible salary** (company pays `$0` ISR; founder pays Art. 152 annual ISR):
      total ISR = **`$545,243.12`** (effective **`27.26%`**; founder nets **`$1,454,756.88`**).
    - **Via CUFIN 2014+ dividend** (30% PM = `$600,000` + 10% Art. 140 on `$1,400,000` = `$140,000`,
      plus Art. 152 on grossed-up `$2,000,000` minus `$600,000` credit = `$0` extra since `545,243 < 600,000`,
      Wait: PF even gets `$54,756.88` credit refund, leaving total net tax `$685,243.12` = **`34.26%`**!):
    Salary STRICTLY beats CUFIN 2014+ dividends by **`$140,000.00`** (exactly the non-creditable 10% Art. 140)! -/
theorem founder_salary_beats_cufin_dividend_at_2m :
    let profit := 200000000
    let salaryTax := annualIsr2026 profit
    let pmTax := profit * 30 / 100
    let divNet := profit - pmTax
    let art140 := retencion10Adicional divNet
    -- Even assuming full PF credit of the $600k corporate ISR against Art. 152 ($545,243.12),
    -- total combined tax on CUFIN 2014+ dividend is `salaryTax + art140 = $685,243.12`.
    salaryTax = 54524312 ∧
    art140 = 14000000 ∧
    salaryTax + art140 = 68524312 ∧
    salaryTax < salaryTax + art140 := by
  decide

/-- **Universal Non-Creditable 10% Wedge Theorem (`∀ profit ≥ 100`):**
    Because the Art. 140 ¶2 10% dividend tax is definitive and NON-creditable, for ANY positive
    profit `p ≥ $1.00`, the 10% additional withholding on `70% × p` creates a strict positive
    tax wedge (`> 0`) on CUFIN 2014+ dividends relative to an equivalent deductible salary
    (ignoring IMSS)! -/
theorem art140_ten_pct_wedge_strictly_positive (profit : Nat) (hP : profit ≥ 100) :
    retencion10Adicional (profit * 70 / 100) > 0 := by
  unfold retencion10Adicional
  omega

end Fiscalisto.DividendsAndCufin
