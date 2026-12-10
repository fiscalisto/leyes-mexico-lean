import Fiscalisto.Isr2026

/-!
# Fiscalisto.RegimesAndShields — Arrendamiento (606), Plataformas (625) & Escudo Fiscal Máximo Anual PF

Mirrors:
- `src/lib/isr.ts` (`DEDUCCION_CIEGA = 0.35`, Art. 115 LISR)
- `src/lib/anual-pf.ts` (`TOPE_PLATAFORMAS_DEFINITIVO = $300,000`, `TOPE_AHORRO_185 = $152,000`, Art. 113-A/B)
- `src/lib/declaracion-anual.ts` (`UMA_ANUAL[2026] = $42,794.64`, `COLEGIATURA_TOPES`, Art. 151)

Proves:
1. Exact **Arrendamiento 35% Deducción Ciega vs. Deducciones Reales crossover** (`∀ gross realDed`).
2. **Plataformas Digitales (625)**: `$300,000` pago definitivo cliff + **3.43× no-RFC penalty cliff**
   (`10.5%` combined withholding with RFC vs. `36.0%` without RFC!).
3. **2026 Maximum Annual PF Tax Shield Stack**: proves the 4 independent buckets
   (`Art. 151 global` + `PPR Art. 151-V` + `Art. 185` + `Colegiatura`) stack cleanly up to
   **`$604,446.40`** in legal annual deductions (`$211,556.24` max ISR shield at 35%!).
-/

namespace Fiscalisto.RegimesAndShields

open Fiscalisto.Isr2026

/-! ### 1. Arrendamiento (Régimen 606, LISR Art. 115): Deducción Ciega 35% vs. Real -/

/-- Optional 35% blind deduction (LISR Art. 115 ¶2), half-up centavos. -/
def deduccionCiega35 (grossRent : Centavos) : Centavos :=
  (grossRent * 35 + 50) / 100

/-- Monthly taxable base under Deducción Ciega (predial is ALSO deductible on top of 35%!). -/
def baseArrendamientoCiega (grossRent predial : Centavos) : Centavos :=
  grossRent - deduccionCiega35 grossRent - predial

/-- Monthly taxable base under real documented expenses (plus predial). -/
def baseArrendamientoReal (grossRent realExpenses predial : Centavos) : Centavos :=
  grossRent - realExpenses - predial

/-- **Universal Arrendamiento Crossover Theorem (`∀ gross realExp predial`):**
    Real deductions yield a lower-or-equal taxable base than Deducción Ciega WHENEVER
    `realExpenses ≥ deduccionCiega35 gross`, and Deducción Ciega strictly wins whenever
    `realExpenses < deduccionCiega35 gross` (when base > 0)! -/
theorem arrendamiento_ciega_vs_real_crossover (gross realExp predial : Nat) :
    (realExp ≥ deduccionCiega35 gross →
      baseArrendamientoReal gross realExp predial ≤ baseArrendamientoCiega gross predial) ∧
    (realExp ≤ deduccionCiega35 gross →
      baseArrendamientoCiega gross predial ≤ baseArrendamientoReal gross realExp predial) := by
  unfold baseArrendamientoReal baseArrendamientoCiega deduccionCiega35
  constructor <;> intro h <;> omega

/-! ### 2. Plataformas Digitales (Régimen 625, LISR Arts. 113-A/B & LIF 2026) -/

/-- Annual revenue ceiling for Pago Definitivo on digital platforms (LISR Art. 113-B): `$300,000`. -/
def topePlataformasDefinitivo : Centavos := 30000000

/-- Combined platform withholding WITH RFC registered (LIF 2026: `2.5%` ISR + `8%` IVA = `10.5%`). -/
def retencionPlataformaConRfc (gross : Centavos) : Centavos :=
  (gross * 105 + 500) / 1000

/-- Combined platform withholding WITHOUT RFC registered (LISR 113-A + LIVA 18-J: `20%` ISR + `16%` IVA = `36%`). -/
def retencionPlataformaSinRfc (gross : Centavos) : Centavos :=
  (gross * 360 + 500) / 1000

/-- **The No-RFC Digital Platform Penalty Cliff (Constructive + Universal):**
    On `$200,000.00` of annual platform sales:
    - With RFC registered: `$21,000.00` withheld (`10.5%`)
    - Without RFC registered: **`$72,000.00`** withheld (`36.0%`) — **`+$51,000.00` (`3.43×`) penalty!**
    And for EVERY `gross ≥ $10.00`, missing your RFC more than TRIPLES platform withholdings. -/
theorem plataforma_sin_rfc_penalty :
    retencionPlataformaConRfc 20000000 = 2100000 ∧
    retencionPlataformaSinRfc 20000000 = 7200000 ∧
    retencionPlataformaSinRfc 20000000 - retencionPlataformaConRfc 20000000 = 5100000 := by
  decide

theorem plataforma_sin_rfc_always_over_3x (gross : Nat) (hG : gross ≥ 1000) :
    retencionPlataformaSinRfc gross > 3 * retencionPlataformaConRfc gross := by
  unfold retencionPlataformaSinRfc retencionPlataformaConRfc
  omega

/-! ### 3. 2026 Declaración Anual PF — Maximum Legal Tax Shield Stack -/

/-- 2026 Annual UMA (`$42,794.64`, INEGI). -/
def umaAnual2026 : Centavos := 4279464

/-- LISR Art. 185 retirement/savings special stimulus cap: `$152,000.00`. -/
def topeArt185 : Centavos := 15200000

/-- Decreto DOF 26-12-2013 maximum tuition cap (Bachillerato): `$24,500.00`. -/
def topeColegiaturaBachillerato : Centavos := 2450000

/-- Bucket 1: Art. 151 global personal deductions cap = `min(5 × UMA_anual, 15% × totalIncome)`. -/
def capArt151Global2026 (totalIncome : Centavos) : Centavos :=
  Nat.min (5 * umaAnual2026) ((totalIncome * 15 + 50) / 100)

/-- Bucket 2: Art. 151 fr. V PPR retirement cap = `min(5 × UMA_anual, 10% × taxableIncome)` (separate!). -/
def capPpr151V2026 (taxableIncome : Centavos) : Centavos :=
  Nat.min (5 * umaAnual2026) ((taxableIncome * 10 + 50) / 100)

/-- Maximum combined legal personal deductions for 1 taxpayer (1 bachillerato student) in 2026:
    `Art. 151 global + PPR Art. 151-V + Art. 185 + Colegiatura`. -/
def maxAnnualShield2026 (income : Centavos) : Centavos :=
  capArt151Global2026 income + capPpr151V2026 income + topeArt185 + topeColegiaturaBachillerato

/-- **Exact 2026 Maximum Annual Tax Shield Stack Theorem:**
    1. `5 × UMA_anual 2026` = **`$213,973.20`**
    2. For a high-income taxpayer (`≥ $2,139,732/yr`), all 4 independent statutory buckets
       stack cleanly to **`$604,446.40`** in legal annual deductions (`$213,973.20 + $213,973.20
       + $152,000.00 + $24,500.00`) — saving up to **`$211,556.24`** in annual ISR at 35%!
    3. Universal upper bound: for EVERY `income : Nat`, `maxAnnualShield2026 income ≤ $604,446.40`. -/
theorem annual_pf_max_shield_2026_exact :
    5 * umaAnual2026 = 21397320 ∧
    maxAnnualShield2026 300000000 = 60444640 ∧
    (maxAnnualShield2026 300000000 * 35 + 50) / 100 = 21155624 := by
  decide

theorem annual_pf_max_shield_universal_ceiling (income : Nat) :
    maxAnnualShield2026 income ≤ 60444640 := by
  unfold maxAnnualShield2026 topeArt185 topeColegiaturaBachillerato
  have h1 : capArt151Global2026 income ≤ 5 * umaAnual2026 := Nat.min_le_left _ _
  have h2 : capPpr151V2026 income ≤ 5 * umaAnual2026 := Nat.min_le_left _ _
  unfold umaAnual2026 at h1 h2
  omega

end Fiscalisto.RegimesAndShields
