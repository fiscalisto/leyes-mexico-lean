import Fiscalisto.Isr2026
import Fiscalisto.PayrollImss2026

/-!
# Fiscalisto.CorporateCompliance — LISR Art. 28 fr. XXX (47%/53%), Franja Fronteriza & LFPIORPI Antilavado

Mirrors:
- `src/lib/isr.ts` (`EXEMPT_PAYROLL_FACTOR = { reduced: 0.47, kept: 0.53 }`, LISR Art. 28 fr. XXX)
- `src/lib/franja-fronteriza.ts` (Decreto Región Fronteriza Norte/Sur: 8% IVA + 1/3 ISR credit = 20% PM)
- `LFPIORPI_Antilavado.pdf` (Arts. 17 & 32 UMA thresholds for cash bans, identification & UIF Avisos)
-/

namespace Fiscalisto.CorporateCompliance

open Fiscalisto.Isr2026
open Fiscalisto.PayrollImss2026

/-! ### 1. LISR Art. 28 fr. XXX — Exempt Payroll Deductibility (47% vs. 53%) -/

/-- Non-deductible share of exempt payroll under LISR Art. 28 fr. XXX:
    - `benefitsKept = true`: 47% non-deductible (`53%` deductible)
    - `benefitsKept = false`: 53% non-deductible (`47%` deductible) -/
def exemptPayrollNonDeductible (exemptPayroll : Centavos) (benefitsKept : Bool) : Centavos :=
  let pct := if benefitsKept then 47 else 53
  (exemptPayroll * pct + 50) / 100

/-- Deductible share of exempt payroll (`exemptPayroll - nonDeductible`). -/
def exemptPayrollDeductible (exemptPayroll : Centavos) (benefitsKept : Bool) : Centavos :=
  exemptPayroll - exemptPayrollNonDeductible exemptPayroll benefitsKept

/-- **Universal Partition Conservation (`∀ exempt kept`):**
    `deductible + nonDeductible = exemptPayroll`, and keeping benefits ALWAYS yields
    higher-or-equal deductibility than reducing them. -/
theorem art28_xxx_partition_and_monotone (exempt : Nat) :
    exemptPayrollDeductible exempt true + exemptPayrollNonDeductible exempt true = exempt ∧
    exemptPayrollDeductible exempt false + exemptPayrollNonDeductible exempt false = exempt ∧
    exemptPayrollDeductible exempt true ≥ exemptPayrollDeductible exempt false := by
  unfold exemptPayrollDeductible exemptPayrollNonDeductible
  simp only [↓reduceIte, Bool.false_eq_true]
  omega

/-- **Art. 28 fr. XXX 6-Point Penalty Cliff (Constructive Proof):**
    On `$1,000,000.00` of annual exempt payroll (aguinaldo, prima vacacional, vales, fondo de ahorro):
    - Keeping benefits (`53%` deductible): `$530,000` deductible / `$470,000` non-deductible.
    - Reducing benefits (`47%` deductible): `$470,000` deductible / `$530,000` non-deductible.
    - Lost deduction = **`$60,000.00`** → **`+$18,000.00`** extra PM ISR (at 30%)! -/
theorem art28_xxx_1m_penalty_exact :
    let ex := 100000000
    exemptPayrollDeductible ex true = 53000000 ∧
    exemptPayrollDeductible ex false = 47000000 ∧
    (exemptPayrollDeductible ex true - exemptPayrollDeductible ex false) * 30 / 100 = 1800000 := by
  decide

/-! ### 2. Decreto Estímulos Región Fronteriza Norte/Sur (8% IVA & 20% Effective PM ISR) -/

/-- Effective PM ISR under Franja Fronteriza 1/3 credit (`30% - 1/3 × 30% = 20%`). -/
def isrPmFrontera (fiscalProfit : Centavos) : Centavos :=
  let grossIsr := (fiscalProfit * 30 + 50) / 100
  let credit := grossIsr / 3
  grossIsr - credit

/-- **Exact 20.00% Effective Corporate Rate & 8% IVA Stimulus Proof:**
    On `$1,000,000.00` fiscal profit in Región Fronteriza (100% regional revenue):
    - Regular PM ISR (30%) = `$300,000.00`
    - Frontera 1/3 credit = `$100,000.00` → Net PM ISR = **`$200,000.00` (exact 20.00%)**! -/
theorem franja_fronteriza_20pct_pm_isr :
    isrPmFrontera 100000000 = 20000000 ∧
    (100000000 * 30 / 100) - isrPmFrontera 100000000 = 10000000 ∧
    (100000000 * 8 / 100) * 2 = (100000000 * 16 / 100) := by
  decide

/-! ### 3. LFPIORPI Antilavado — Exact 2026 UMA Thresholds (Arts. 17 & 32) -/

/-- LFPIORPI Art. 32 fr. I: Cash payment ban for real estate (`8,025 UMAs`). -/
def lfpiorpiRealEstateCashBan2026 : Centavos := 8025 * umaDiaria2026

/-- LFPIORPI Art. 32 fr. II–VII & Art. 17 fr. XV: Cash ban (vehicles/jewelry/watches) &
    real-estate leasing UIF Aviso (`3,210 UMAs`). -/
def lfpiorpiAviso3210Uma2026 : Centavos := 3210 * umaDiaria2026

/-- LFPIORPI Art. 17 fr. XV: Real-estate leasing KYC identification threshold (`1,605 UMAs`). -/
def lfpiorpiRentId1605Uma2026 : Centavos := 1605 * umaDiaria2026

/-- **Exact 2026 LFPIORPI Antilavado Triggers (at `UMA = $117.31`):**
    - Real estate cash ban (`8,025 UMA`): **`$941,412.75`**
    - Vehicles/jewelry cash ban & leasing UIF Aviso (`3,210 UMA`): **`$376,565.10`**
    - Leasing KYC identification (`1,605 UMA`): **`$188,282.55`** (exact half of Aviso!). -/
theorem lfpiorpi_2026_thresholds_exact :
    lfpiorpiRealEstateCashBan2026 = 94141275 ∧
    lfpiorpiAviso3210Uma2026 = 37656510 ∧
    lfpiorpiRentId1605Uma2026 = 18828255 ∧
    lfpiorpiRentId1605Uma2026 * 2 = lfpiorpiAviso3210Uma2026 := by
  decide

end Fiscalisto.CorporateCompliance
