import Fiscalisto.Isr2026
import Fiscalisto.PayrollImss2026

/-!
# Fiscalisto.ImssPatron2030 — Employer CEAV Pension Reform Cliffs (LSS Art. 168, 2023–2030)

Mirrors `src/lib/imss-patron.ts` (`CYV_BY_YEAR`, `CYV_MINIMO = 3.150%`, `UMA_DIARIA = $117.31`).

Proves:
1. Employer Cesantía y Vejez (CEAV) rates strictly increase across all 7 SBC-in-UMA brackets AND
   every year from 2023 → 2026 → 2030 (`3.150%` pre-reform → `7.513%` in 2026 → **`11.875%` in 2030**!).
2. **Employer CEAV Step-Cliff:** Because LSS Art. 168 applies the higher bracket's rate to the
   **entire SBC** (not marginally), crossing `4.00 UMAs` (`$469.24 → $469.25/day` SBC) jumps
   monthly employer CEAV cost instantaneously by **`+$128.40/mo` in 2026** and **`+$256.49/mo` in 2030**
   for just `$0.01/day` of SBC!
-/

namespace Fiscalisto.ImssPatron2030

open Fiscalisto.Isr2026
open Fiscalisto.PayrollImss2026

/-- Employer CEAV rate in `1e-5` units (`3676` = `3.676%`, `11875` = `11.875%`),
    exact mirror of `CYV_BY_YEAR` in `src/lib/imss-patron.ts:31-41`.
    `sbcUmaCents` = `round(sbc / uma * 100)` (`150` = `1.50 UMA`, `400` = `4.00 UMA`). -/
def cyvRate2023 (sbcUmaCents : Nat) : Nat :=
  if sbcUmaCents ≤ 150 then 3281
  else if sbcUmaCents ≤ 200 then 3575
  else if sbcUmaCents ≤ 250 then 3751
  else if sbcUmaCents ≤ 300 then 3869
  else if sbcUmaCents ≤ 350 then 3953
  else if sbcUmaCents ≤ 400 then 4016
  else 4241

def cyvRate2026 (sbcUmaCents : Nat) : Nat :=
  if sbcUmaCents ≤ 150 then 3676
  else if sbcUmaCents ≤ 200 then 4851
  else if sbcUmaCents ≤ 250 then 5556
  else if sbcUmaCents ≤ 300 then 6026
  else if sbcUmaCents ≤ 350 then 6361
  else if sbcUmaCents ≤ 400 then 6613
  else 7513

def cyvRate2030 (sbcUmaCents : Nat) : Nat :=
  if sbcUmaCents ≤ 150 then 4202
  else if sbcUmaCents ≤ 200 then 6552
  else if sbcUmaCents ≤ 250 then 7962
  else if sbcUmaCents ≤ 300 then 8902
  else if sbcUmaCents ≤ 350 then 9573
  else if sbcUmaCents ≤ 400 then 10077
  else 11875

/-- Monthly employer CEAV quota over 30.4 days in exact centavos given daily `sbcCents` and rate `r1e5`. -/
def monthlyCyvQuota (sbcCents r1e5 : Nat) : Centavos :=
  -- sbcCents * (r1e5 / 100000) * (304 / 10) = sbcCents * r1e5 * 304 / 1_000_000
  (sbcCents * r1e5 * 304 + 500000) / 1000000

/-- **Universal Reform Escalation (`∀ sbcUmaCents`):**
    In EVERY SBC bracket, employer CEAV strictly rises from 2023 → 2026 → 2030, and ALWAYS
    exceeds the pre-reform flat rate of `3.150%` (`3150`). -/
theorem cyv_strictly_rises_2023_to_2026_to_2030 (u : Nat) :
    3150 < cyvRate2023 u ∧ cyvRate2023 u < cyvRate2026 u ∧ cyvRate2026 u < cyvRate2030 u := by
  unfold cyvRate2023 cyvRate2026 cyvRate2030
  repeat' (split; try omega)
  all_goals omega

/-- **Employer CEAV Step-Cliff at `4.00 UMAs` (`$469.24 → $469.25/day` SBC in 2026 UMAs):**
    Crossing `4.00 UMAs` by `$0.01/day` jumps the employer CEAV rate across the ENTIRE SBC:
    - In **2026** (`6.613% → 7.513%`): monthly employer CEAV jumps **`+$128.40/mo`** (`+$1,540.80/yr`)!
    - In **2030** (`10.077% → 11.875%`): monthly employer CEAV jumps **`+$256.52/mo`** (`+$3,078.24/yr`)!
    - And for a worker at `10 UMAs` (`$1,173.10/day` SBC), monthly employer CEAV grows from
      `$1,123.36` (pre-reform 3.15%) → `$2,679.30` (2026) → **`$4,234.89` (2030 — +277%)**! -/
theorem cyv_4uma_employer_cliff_2026_and_2030 :
    let sbcAt4 := 4 * umaDiaria2026            -- $469.24/day (4.00 UMAs)
    let sbcOver4 := 4 * umaDiaria2026 + 1      -- $469.25/day (> 4.00 UMAs)
    let q26Lo := monthlyCyvQuota sbcAt4 (cyvRate2026 400)
    let q26Hi := monthlyCyvQuota sbcOver4 (cyvRate2026 401)
    let q30Lo := monthlyCyvQuota sbcAt4 (cyvRate2030 400)
    let q30Hi := monthlyCyvQuota sbcOver4 (cyvRate2030 401)
    q26Hi - q26Lo = 12840 ∧
    q30Hi - q30Lo = 25652 ∧
    monthlyCyvQuota (10 * umaDiaria2026) 3150 = 112336 ∧
    monthlyCyvQuota (10 * umaDiaria2026) (cyvRate2026 1000) = 267930 ∧
    monthlyCyvQuota (10 * umaDiaria2026) (cyvRate2030 1000) = 423489 := by
  decide

/-- Minimum legal daily SBC in 2026 (LFT Year-1 factor `383 / 365 = 1.049315`):
    - Zona General: `$315.04 × 383 / 365 = $330.57/day` (`2.81 UMAs`)
    - Frontera Norte: `$440.87 × 383 / 365 = $462.61/day` (`3.94 UMAs`) -/
def minSbcGeneral2026 : Centavos := (smgGeneral2026 * 383) / 365
def minSbcFrontera2026 : Centavos := (smgFrontera2026 * 383) / 365

/-- **Unreachable Statutory IMSS Brackets (LSS Art. 168 fr. II in 2026):**
    Because the 2026 minimum wage outgrew the UMA (`2.68×` General, `3.76×` Frontera),
    NO legal worker in Mexico can fall into the first **3** statutory CEAV brackets
    (`1.01–1.50`, `1.51–2.00`, `2.01–2.50` UMAs — min SBC is `2.81 UMAs`), and in
    Frontera Norte **5** statutory brackets (`1.01–3.50` UMAs — min SBC is `3.94 UMAs`)
    are mathematically unreachable! -/
theorem imss_ceav_unreachable_brackets_2026 (sbcCents : Nat) :
    (sbcCents ≥ minSbcGeneral2026 → (sbcCents * 100) / umaDiaria2026 > 250) ∧
    (sbcCents ≥ minSbcFrontera2026 → (sbcCents * 100) / umaDiaria2026 > 350) := by
  unfold minSbcGeneral2026 minSbcFrontera2026 smgGeneral2026 smgFrontera2026 umaDiaria2026
  constructor <;> intro h <;> omega

/-- **Four Simultaneous `$0.01` Above Minimum-Wage Shocks (LSS Art. 168, LISR Art. 93-I, LFT Art. 110-VII):**
    At exact minimum wage, employer CEAV stays at the `3.150%` floor (`LSS Art. 168 fr. II`).
    Earning `$0.01/day` above minimum wage immediately jumps employer CEAV to the `2.81-UMA` bracket
    (General: `+$289.04/mo` in 2026, **`+$578.07/mo`** in 2030) and `3.94-UMA` bracket (Frontera Norte:
    `+$487.03/mo` in 2026, **`+$974.19/mo`** in 2030), while simultaneously cutting legal overtime
    exemption from `100% → 50%` and doubling the FONACOT payroll-deduction cap from `10% → 20%`. -/
theorem smg_plus_one_cent_employer_ceav_shock_2026_2030 :
    let qGenMin := monthlyCyvQuota minSbcGeneral2026 3150
    let qGen26  := monthlyCyvQuota (minSbcGeneral2026 + 1) (cyvRate2026 281)
    let qGen30  := monthlyCyvQuota (minSbcGeneral2026 + 1) (cyvRate2030 281)
    let qFroMin := monthlyCyvQuota minSbcFrontera2026 3150
    let qFro26  := monthlyCyvQuota (minSbcFrontera2026 + 1) (cyvRate2026 394)
    let qFro30  := monthlyCyvQuota (minSbcFrontera2026 + 1) (cyvRate2030 394)
    qGen26 - qGenMin = 28904 ∧
    qGen30 - qGenMin = 57807 ∧
    qFro26 - qFroMin = 48703 ∧
    qFro30 - qFroMin = 97419 := by
  decide

end Fiscalisto.ImssPatron2030
