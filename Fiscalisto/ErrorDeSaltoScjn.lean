import Fiscalisto.Isr2026
import Fiscalisto.PayrollImss2026
import Fiscalisto.ResicoAndSavings
import Fiscalisto.CorporatePmAndCu
import Fiscalisto.ReformasVerificadas

/-!
# Fiscalisto.ErrorDeSaltoScjn — SCJN Constitutional «Error de Salto» Doctrine (Lean 4)

Formalizes the Supreme Court of Mexico (SCJN) proportionality doctrine on progressive tax tables
(*Jurisprudencias P./J. 90/99 & P./J. 109/99*, CPEUM Art. 31 fr. IV):

> A tax table commits an unconstitutional **«error de salto»** whenever an increase in the taxable
> base (`ΔI = b - a > 0`) causes a strictly larger increase in the tax due (`ΔT = T(b) - T(a) > ΔI`),
> leaving the taxpayer with **less net income after earning more**.

This module defines the universal predicate `HasErrorDeSalto` and `SatisfiesNoErrorDeSalto`, and
proves:
1. **Four Active Statutory Violations in Mexican Tax Law (2026–2027):**
   - **Subsidio al Empleo 2026 (`$11,492.66 → $11,492.67`):** `ΔI = $0.01`, `ΔT = $535.65` (**53,565×** the income gain!).
   - **Frontera Norte Minimum Wage 2026 (`$440.87 → $440.88/day`):** `ΔI = $0.30/mo`, `ΔT = $1,487.91/mo`.
   - **RESICO (`$2,500,000.00 → $2,500,000.01`):** `ΔI = $0.01`, `ΔT = $12,500.00` (**1,250,000×** the income gain!).
   - **Reforma LISR 2027 Art. 78-C (`$50,000,000.00 → $50,000,000.01`):** `ΔI = $0.01`, `ΔT = $750,000.00` (**75,000,000×** the income gain!).
2. **Universal Compliance of Our Marginal / Phase-Out Reforms:**
   - Proves `∀ a ≤ b`, our proposed marginal RESICO (`resicoIsrMarginal`) and gradual Subsidio
     phase-out (`netIsrReformaSubsidio`) satisfy `SatisfiesNoErrorDeSalto` (`ΔT ≤ ΔI`) at every
     single centavo!
-/

namespace Fiscalisto.ErrorDeSaltoScjn

open Fiscalisto.Isr2026
open Fiscalisto.PayrollImss2026
open Fiscalisto.ResicoAndSavings
open Fiscalisto.CorporatePmAndCu
open Fiscalisto.ReformasVerificadas

/-- SCJN «Error de Salto» witness: earning `b > a` increases tax `T b - T a` by strictly more
    than the additional income `b - a`. -/
def HasErrorDeSalto (taxFn : Nat → Nat) (a b : Nat) : Prop :=
  a < b ∧ taxFn b - taxFn a > b - a

/-- Universal SCJN Proportionality (No «Error de Salto» on `[lo, hi]`):
    for every `lo ≤ a ≤ b ≤ hi`, the tax increase never exceeds the income increase (`ΔT ≤ ΔI`). -/
def SatisfiesNoErrorDeSalto (taxFn : Nat → Nat) (lo hi : Nat) : Prop :=
  ∀ a b : Nat, lo ≤ a → a ≤ b → b ≤ hi → taxFn b - taxFn a ≤ b - a

/-- **Violation 1 — Subsidio al Empleo 2026 (`$11,492.66 → $11,492.67`):**
    `ΔI = 1¢`, `ΔT = 53,565¢` (**53,565×** the extra centavo). -/
theorem scjn_error_de_salto_subsidio_2026 :
    HasErrorDeSalto (fun g => netIsr g) 1149266 1149267 ∧
    netIsr 1149267 - netIsr 1149266 = 53565 := by
  unfold HasErrorDeSalto
  decide

/-- **Violation 2 — Frontera Norte SMG 2026 (`$440.87 → $440.88/day`):**
    Monthly gross rises by `30¢` (`$13,402.45 → $13,402.75`), while total payroll tax + IMSS
    jumps by **`$1,487.91/mo`** (`148,791¢`, leaving net pay `−$1,487.61` lower). -/
theorem scjn_error_de_salto_frontera_smg_2026 :
    let g0 := monthlyGross304 44087
    let g1 := monthlyGross304 44088
    let t0 := g0 - fullMonthlyNet 44087 smgFrontera2026
    let t1 := g1 - fullMonthlyNet 44088 smgFrontera2026
    g1 - g0 = 30 ∧ t1 - t0 = 148791 ∧ t1 - t0 > g1 - g0 := by
  decide

/-- **Violation 3 — RESICO Full-Income Bracket Jump (`$2,500,000.00 → $2,500,000.01`):**
    `ΔI = 1¢`, `ΔT = $12,500.00` (**1,250,000×** the extra centavo). -/
theorem scjn_error_de_salto_resico_2_5m :
    HasErrorDeSalto (fun inc => resicoAnnualIsr 2026 inc) 250000000 250000001 ∧
    resicoAnnualIsr 2026 250000001 - resicoAnnualIsr 2026 250000000 = 1250000 := by
  unfold HasErrorDeSalto
  decide

/-- **Violation 4 — Reforma LISR 2027 Art. 78-C (`$50,000,000.00 → $50,000,000.01`):**
    With `$5M` profit and `$5M` prior loss, `ΔI = 1¢` triggers `ΔT = $750,000.00`
    (**75,000,000×** the extra centavo). -/
theorem scjn_error_de_salto_art78c_2027 :
    let taxAt := fun rev =>
      ((500000000 - maxLossApplied2027 rev 500000000 500000000) * 30) / 100
    HasErrorDeSalto taxAt 5000000000 5000000001 ∧
    taxAt 5000000001 - taxAt 5000000000 = 75000000 := by
  unfold HasErrorDeSalto
  decide

/-- **Universal SCJN Compliance — Proposed Marginal RESICO (`∀ a ≤ b`):**
    Under `resicoIsrMarginal`, for EVERY pair of annual incomes `a ≤ b`,
    `ΔT ≤ ΔI` (zero «error de salto» anywhere on `ℕ`). -/
theorem scjn_no_error_de_salto_resico_reforma (a b : Nat) (h : a ≤ b) :
    resicoIsrMarginal b - resicoIsrMarginal a ≤ b - a := by
  have hNet := resico_reforma_marginal_monotona a b h
  unfold resicoNetoMarginal at hNet
  have ha : resicoIsrMarginal a ≤ a := by
    unfold resicoIsrMarginal
    repeat' (split; try omega)
    all_goals omega
  have hb : resicoIsrMarginal b ≤ b := by
    unfold resicoIsrMarginal
    repeat' (split; try omega)
    all_goals omega
  omega

/-- **Universal SCJN Compliance — Proposed Gradual Subsidio (`$11,492.66` to `$12,563.96`):**
    Replacing the hard cutoff with the 50% gradual phase-out satisfies `SatisfiesNoErrorDeSalto`
    across the entire former dead zone (`ΔT ≤ ΔI` at every centavo). -/
theorem scjn_no_error_de_salto_subsidio_reforma :
    SatisfiesNoErrorDeSalto netIsrReformaSubsidio 1149266 1256396 := by
  intro a b hLo hLe hHi
  have hNet := subsidio_reforma_monotona_zona_muerta a b hLo hLe hHi
  unfold netPayReformaSubsidio at hNet
  have ha : netIsrReformaSubsidio a ≤ a := by
    unfold netIsrReformaSubsidio subsidioTope2026 subsidioFebDec2026
    have h1 : ¬(a = 0) := by omega
    have h2 : a ≤ 1256396 := by omega
    simp only [h1, h2, ↓reduceIte]
    by_cases hc : a ≤ 1149266
    · have heq : a = 1149266 := by omega
      subst heq; decide
    · simp only [hc, ↓reduceIte]; omega
  have hb : netIsrReformaSubsidio b ≤ b := by
    unfold netIsrReformaSubsidio subsidioTope2026 subsidioFebDec2026
    have h1 : ¬(b = 0) := by omega
    simp only [h1, hHi, ↓reduceIte]
    by_cases hc : b ≤ 1149266
    · have heq : b = 1149266 := by omega
      subst heq; decide
    · simp only [hc, ↓reduceIte]; omega
  omega

end Fiscalisto.ErrorDeSaltoScjn
