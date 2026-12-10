import Fiscalisto.Isr2026
import Fiscalisto.PayrollImss2026

/-!
# Fiscalisto.JornadaAndLabor2027 — Reforma Jornada 40h (2026–2030) & Prestaciones LFT / LISR Art. 93

Formalizes:
1. **2026–2030 Workweek Reduction (LFT Arts. 58–68 & Transitorios Segundo/Cuarto, DOF 2026):**
   - Exact ordinary workweek schedule (`48, 46, 44, 42, 40` h/week)
   - Constitutional compatibility (`Cuarto` double-overtime cap `9, 9, 10, 11, 12` ≤ CPEUM 123-A XI `12 h`)
   - **Hours conservation** across ordinary, double-pay, and triple-pay bands (`∀ totalHours`)
   - **Art. 68 literal-reading ambiguity in 2027–2029** (9 h text in Art. 68 vs. Transitorio Cuarto's 10/11 h)
     and exact **2030 convergence theorem** (`∀ h`, both readings agree in 2030!)
2. **LISR Art. 93 XIV & LFT Labor Exemptions (2026 UMA `$117.31`):**
   - Aguinaldo exemption (`30 × UMA = $3,519.30`), PTU & Prima Vacacional (`15 × UMA = $1,759.65`)
   - Prima de Antigüedad daily salary cap (`2 × SMG`, LFT Art. 162 & 486)
   - Vacation days monotonicity under LFT Art. 76 ("Vacaciones Dignas")
-/

namespace Fiscalisto.JornadaAndLabor2027

open Fiscalisto.Isr2026
open Fiscalisto.PayrollImss2026

/-! ### 1. Jornada 40 Horas (2026–2030 Transition) -/

/-- Ordinary weekly workweek cap (in hours) by calendar year under the 2026 LFT reform. -/
def ordinaryCap (year : Nat) : Nat :=
  if year ≤ 2026 then 48
  else if year = 2027 then 46
  else if year = 2028 then 44
  else if year = 2029 then 42
  else 40

/-- Transitorio Cuarto double-overtime weekly cap (hours/week) during transition. -/
def transitorioDoubleCap (year : Nat) : Nat :=
  if year ≤ 2027 then 9
  else if year = 2028 then 10
  else if year = 2029 then 11
  else 12

/-- Reading A (Transitorio Cuarto): double-pay overtime extends up to `transitorioDoubleCap year`. -/
def splitHoursTransitorio (year totalHours : Nat) : Nat × Nat × Nat :=
  let ord := Nat.min totalHours (ordinaryCap year)
  let rem := totalHours - ord
  let dbl := Nat.min rem (transitorioDoubleCap year)
  let trp := rem - dbl
  (ord, dbl, trp)

/-- Reading B (Literal Art. 68 ¶2 unamended 9h threshold before 2030, 12h in 2030). -/
def art68LiteralDoubleCap (year : Nat) : Nat :=
  if year < 2030 then 9 else 12

def splitHoursLiteral (year totalHours : Nat) : Nat × Nat × Nat :=
  let ord := Nat.min totalHours (ordinaryCap year)
  let rem := totalHours - ord
  let dbl := Nat.min rem (art68LiteralDoubleCap year)
  let trp := rem - dbl
  (ord, dbl, trp)

/-- **Constitutional Compatibility (`∀ year`):**
    The transitional double-overtime cap NEVER exceeds CPEUM Art. 123-A XI's 12-hour ceiling. -/
theorem jornada_constitutional_cap (year : Nat) :
    transitorioDoubleCap year ≤ 12 := by
  unfold transitorioDoubleCap
  split; · omega
  split; · omega
  split <;> omega

/-- **Exact Hours Conservation (`∀ year totalHours`):**
    No worked hour is ever lost or double-counted across ordinary, double-pay, and triple-pay bands. -/
theorem jornada_hours_conservation (year totalHours : Nat) :
    let (ord, dbl, trp) := splitHoursTransitorio year totalHours
    ord + dbl + trp = totalHours := by
  unfold splitHoursTransitorio
  dsimp only
  have h1 : Nat.min totalHours (ordinaryCap year) ≤ totalHours := Nat.min_le_left _ _
  have h2 : Nat.min (totalHours - Nat.min totalHours (ordinaryCap year))
      (transitorioDoubleCap year) ≤ totalHours - Nat.min totalHours (ordinaryCap year) :=
    Nat.min_le_left _ _
  omega

/-- **Constructive Statutory Ambiguity (2028 & 2029):**
    For a worker logging 54 hours in 2028 (44h ordinary + 10h overtime) or 53 hours in 2029
    (42h ordinary + 11h overtime), Transitorio Cuarto pays ALL overtime at 2× while literal
    Art. 68 ¶2 pays the hours above 9h at 3× — strictly changing weekly overtime pay! -/
theorem jornada_art68_ambiguity_2028_2029 :
    splitHoursTransitorio 2028 54 ≠ splitHoursLiteral 2028 54 ∧
    splitHoursTransitorio 2029 53 ≠ splitHoursLiteral 2029 53 := by
  decide

/-- **Universal 2030 Convergence Theorem (`∀ totalHours`):**
    Starting in 2030 (40h ordinary week, 12h double-overtime ceiling), BOTH readings provably
    produce the exact same hour split for EVERY possible weekly schedule! -/
theorem jornada_converges_in_2030 (totalHours : Nat) :
    splitHoursTransitorio 2030 totalHours = splitHoursLiteral 2030 totalHours := by
  unfold splitHoursTransitorio splitHoursLiteral transitorioDoubleCap art68LiteralDoubleCap
  rfl

/-! ### 2. LISR Art. 93 XIV Exemptions & LFT Art. 76 Vacations (`src/lib/nomina-calc.ts`) -/

/-- Aguinaldo tax-exempt cap (LISR Art. 93 XIV): `30 × UMA 2026` = `$3,519.30 MXN`. -/
def aguinaldoExempt2026 : Centavos := 30 * umaDiaria2026

/-- PTU & Prima Vacacional tax-exempt cap (LISR Art. 93 XIV): `15 × UMA 2026` = `$1,759.65 MXN`. -/
def ptuPrimaExempt2026 : Centavos := 15 * umaDiaria2026

/-- Exact 2026 statutory exemption values (`$3,519.30` and `$1,759.65`). -/
theorem art93_exemptions_2026_exact :
    aguinaldoExempt2026 = 351930 ∧ ptuPrimaExempt2026 = 175965 := by
  decide

/-- LFT Art. 162 & 486 Prima de Antigüedad daily wage cap (`min(daily, 2 × SMG)`). -/
def primaAntiguedadDailyBase (dailyCents minWageCents : Nat) : Nat :=
  Nat.min dailyCents (2 * minWageCents)

/-- Universal cap: Prima de Antigüedad base NEVER exceeds `2 × SMG` nor the worker's own wage. -/
theorem prima_antiguedad_cap_sound (daily minWage : Nat) :
    primaAntiguedadDailyBase daily minWage ≤ 2 * minWage ∧
    primaAntiguedadDailyBase daily minWage ≤ daily := by
  unfold primaAntiguedadDailyBase
  exact ⟨Nat.min_le_right _ _, Nat.min_le_left _ _⟩

/-- LFT Art. 76 ("Vacaciones Dignas") vacation days by completed years of service
    (mirrors `diasVacaciones` in `src/lib/nomina-calc.ts:113-117`). -/
def diasVacaciones (years : Nat) : Nat :=
  let y := if years ≤ 1 then 1 else years
  if y ≤ 5 then 10 + 2 * y
  else 20 + 2 * ((y - 5 + 4) / 5)

/-- **Universal Monotonicity & Statutory Floor of LFT Art. 76:**
    For EVERY seniority `y : Nat`, vacation days are `≥ 12` (never below Year-1 minimum) and
    monotonically non-decreasing with seniority (`y₁ ≤ y₂ → diasVacaciones y₁ ≤ diasVacaciones y₂`). -/
theorem vacaciones_dignas_floor_and_monotone (y₁ y₂ : Nat) (h : y₁ ≤ y₂) :
    diasVacaciones y₁ ≥ 12 ∧ diasVacaciones y₁ ≤ diasVacaciones y₂ := by
  unfold diasVacaciones
  dsimp only
  constructor
  · split <;> split <;> omega
  · repeat' (split; try omega)
    all_goals omega

end Fiscalisto.JornadaAndLabor2027
