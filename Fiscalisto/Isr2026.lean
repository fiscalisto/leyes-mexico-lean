/-!
# Fiscalisto.Isr2026 — Formal Model of RMF 2026 Anexo 8 ISR & Subsidio para el Empleo

Mirrors `src/lib/isr-tables.ts` (`ACCUMULATED_2026`, `applyTariff`) and `src/lib/nomina-calc.ts`
(`SUBSIDIO_TOPE`, `SUBSIDIO_MENSUAL`, `SUBSIDIO_MENSUAL_ENERO`) in exact centavo `Nat` arithmetic.

Every theorem is machine-checked by the Lean 4 kernel with zero `sorry` and zero `native_decide`.
-/

namespace Fiscalisto.Isr2026

/-- Monetary amounts in exact Mexican centavos (`100 = $1.00 MXN`).
    Elaborates directly to `Nat` so `omega` works without unfolding overhead. -/
macro "Centavos" : term => `(Nat)

/-- One SAT tariff bracket (LISR Arts. 96, 106, 152): `[lower, fixed, rateBps]`. -/
structure Bracket where
  lower : Centavos
  fixed : Centavos
  /-- Marginal tax rate in basis points (`192` = 1.92%, `3500` = 35.00%). -/
  rateBps : Nat
  deriving Repr, DecidableEq

/-- Anexo 8 RMF 2026, B.VI (DOF 28-12-2025): Monthly ISR tariff (Art. 96 LISR). -/
def monthly2026 : List Bracket :=
  [ { lower := 1,        fixed := 0,        rateBps := 192  }
  , { lower := 84460,    fixed := 1622,     rateBps := 640  }
  , { lower := 716852,   fixed := 42095,    rateBps := 1088 }
  , { lower := 1259803,  fixed := 101168,   rateBps := 1600 }
  , { lower := 1464465,  fixed := 133914,   rateBps := 1792 }
  , { lower := 1753365,  fixed := 185684,   rateBps := 2136 }
  , { lower := 3536284,  fixed := 566516,   rateBps := 2352 }
  , { lower := 5573669,  fixed := 1045709,  rateBps := 3000 }
  , { lower := 10641051, fixed := 2565923,  rateBps := 3200 }
  , { lower := 14188067, fixed := 3700969,  rateBps := 3400 }
  , { lower := 42564200, fixed := 13348854, rateBps := 3500 }
  ]

/-- Anexo 8 RMF 2026, B.VI Month 12 (DOF 28-12-2025): Annual ISR tariff (Art. 152 LISR). -/
def annual2026 : List Bracket :=
  [ { lower := 1,         fixed := 0,         rateBps := 192  }
  , { lower := 1013512,   fixed := 19459,     rateBps := 640  }
  , { lower := 8602212,   fixed := 505137,    rateBps := 1088 }
  , { lower := 15117620,  fixed := 1214013,   rateBps := 1600 }
  , { lower := 17573567,  fixed := 1606964,   rateBps := 1792 }
  , { lower := 21040370,  fixed := 2228214,   rateBps := 2136 }
  , { lower := 42435398,  fixed := 6798192,   rateBps := 2352 }
  , { lower := 66884015,  fixed := 12548507,  rateBps := 3000 }
  , { lower := 127692599, fixed := 30791081,  rateBps := 3200 }
  , { lower := 170256798, fixed := 44411623,  rateBps := 3400 }
  , { lower := 510770393, fixed := 160186246, rateBps := 3500 }
  ]

/-- Exact half-up formula matching `applyTariff` in `src/lib/isr-tables.ts:324-326`. -/
def evalBracket (b : Bracket) (base : Centavos) : Centavos :=
  ((base - b.lower) * b.rateBps + b.fixed * 10000 + 5000) / 10000

/-- Select the last bracket whose `lower ≤ base` (mirrors `tariffRowOf`). -/
def selectBracket (rows : List Bracket) (base : Centavos) : Bracket :=
  match rows with
  | [] => { lower := 1, fixed := 0, rateBps := 0 }
  | r :: rs => rs.foldl (fun acc b => if base ≥ b.lower then b else acc) r

/-- Apply a SAT tariff table to an income in exact centavos. -/
def applyTariff (rows : List Bracket) (base : Centavos) : Centavos :=
  if base = 0 then 0 else evalBracket (selectBracket rows base) base

/-- Direct piecewise monthly 2026 ISR (structurally friendly for `omega` proofs). -/
def monthlyIsr2026 (g : Centavos) : Centavos :=
  if g = 0 then 0
  else if g < 84460    then ((g - 1)        * 192  + 0            + 5000) / 10000
  else if g < 716852   then ((g - 84460)    * 640  + 16220000     + 5000) / 10000
  else if g < 1259803  then ((g - 716852)   * 1088 + 420950000    + 5000) / 10000
  else if g < 1464465  then ((g - 1259803)  * 1600 + 1011680000   + 5000) / 10000
  else if g < 1753365  then ((g - 1464465)  * 1792 + 1339140000   + 5000) / 10000
  else if g < 3536284  then ((g - 1753365)  * 2136 + 1856840000   + 5000) / 10000
  else if g < 5573669  then ((g - 3536284)  * 2352 + 5665160000   + 5000) / 10000
  else if g < 10641051 then ((g - 5573669)  * 3000 + 10457090000  + 5000) / 10000
  else if g < 14188067 then ((g - 10641051) * 3200 + 25659230000  + 5000) / 10000
  else if g < 42564200 then ((g - 14188067) * 3400 + 37009690000  + 5000) / 10000
  else                      ((g - 42564200) * 3500 + 133488540000 + 5000) / 10000

/-- Direct piecewise annual 2026 ISR (Art. 152). -/
def annualIsr2026 (g : Centavos) : Centavos :=
  if g = 0 then 0
  else if g < 1013512   then ((g - 1)         * 192  + 0              + 5000) / 10000
  else if g < 8602212   then ((g - 1013512)   * 640  + 194590000      + 5000) / 10000
  else if g < 15117620  then ((g - 8602212)   * 1088 + 5051370000     + 5000) / 10000
  else if g < 17573567  then ((g - 15117620)  * 1600 + 12140130000    + 5000) / 10000
  else if g < 21040370  then ((g - 17573567)  * 1792 + 16069640000    + 5000) / 10000
  else if g < 42435398  then ((g - 21040370)  * 2136 + 22282140000    + 5000) / 10000
  else if g < 66884015  then ((g - 42435398)  * 2352 + 67981920000    + 5000) / 10000
  else if g < 127692599 then ((g - 66884015)  * 3000 + 125485070000   + 5000) / 10000
  else if g < 170256798 then ((g - 127692599) * 3200 + 307910810000   + 5000) / 10000
  else if g < 510770393 then ((g - 170256798) * 3400 + 444116230000   + 5000) / 10000
  else                       ((g - 510770393) * 3500 + 1601862460000  + 5000) / 10000

/-- Helper: evaluate `List.foldl` on a sorted list of brackets cleanly in O(n) cases. -/
private theorem selectBracket_monthly_eq (g : Nat) (hg : g ≠ 0) :
    evalBracket (selectBracket monthly2026 g) g = monthlyIsr2026 g := by
  unfold selectBracket monthly2026 evalBracket monthlyIsr2026
  simp only [hg, ↓reduceIte, List.foldl]
  by_cases h1 : g < 84460
  · have : ¬(g ≥ 84460) := by omega
    have : ¬(g ≥ 716852) := by omega
    have : ¬(g ≥ 1259803) := by omega
    have : ¬(g ≥ 1464465) := by omega
    have : ¬(g ≥ 1753365) := by omega
    have : ¬(g ≥ 3536284) := by omega
    have : ¬(g ≥ 5573669) := by omega
    have : ¬(g ≥ 10641051) := by omega
    have : ¬(g ≥ 14188067) := by omega
    have : ¬(g ≥ 42564200) := by omega
    simp [*]
  by_cases h2 : g < 716852
  · have : g ≥ 84460 := by omega
    have : ¬(g ≥ 716852) := by omega
    have : ¬(g ≥ 1259803) := by omega
    have : ¬(g ≥ 1464465) := by omega
    have : ¬(g ≥ 1753365) := by omega
    have : ¬(g ≥ 3536284) := by omega
    have : ¬(g ≥ 5573669) := by omega
    have : ¬(g ≥ 10641051) := by omega
    have : ¬(g ≥ 14188067) := by omega
    have : ¬(g ≥ 42564200) := by omega
    simp [*]
  by_cases h3 : g < 1259803
  · have : g ≥ 716852 := by omega
    have : ¬(g ≥ 1259803) := by omega
    have : ¬(g ≥ 1464465) := by omega
    have : ¬(g ≥ 1753365) := by omega
    have : ¬(g ≥ 3536284) := by omega
    have : ¬(g ≥ 5573669) := by omega
    have : ¬(g ≥ 10641051) := by omega
    have : ¬(g ≥ 14188067) := by omega
    have : ¬(g ≥ 42564200) := by omega
    simp [*]
  by_cases h4 : g < 1464465
  · have : g ≥ 1259803 := by omega
    have : ¬(g ≥ 1464465) := by omega
    have : ¬(g ≥ 1753365) := by omega
    have : ¬(g ≥ 3536284) := by omega
    have : ¬(g ≥ 5573669) := by omega
    have : ¬(g ≥ 10641051) := by omega
    have : ¬(g ≥ 14188067) := by omega
    have : ¬(g ≥ 42564200) := by omega
    simp [*]
  by_cases h5 : g < 1753365
  · have : g ≥ 1464465 := by omega
    have : ¬(g ≥ 1753365) := by omega
    have : ¬(g ≥ 3536284) := by omega
    have : ¬(g ≥ 5573669) := by omega
    have : ¬(g ≥ 10641051) := by omega
    have : ¬(g ≥ 14188067) := by omega
    have : ¬(g ≥ 42564200) := by omega
    simp [*]
  by_cases h6 : g < 3536284
  · have : g ≥ 1753365 := by omega
    have : ¬(g ≥ 3536284) := by omega
    have : ¬(g ≥ 5573669) := by omega
    have : ¬(g ≥ 10641051) := by omega
    have : ¬(g ≥ 14188067) := by omega
    have : ¬(g ≥ 42564200) := by omega
    simp [*]
  by_cases h7 : g < 5573669
  · have : g ≥ 3536284 := by omega
    have : ¬(g ≥ 5573669) := by omega
    have : ¬(g ≥ 10641051) := by omega
    have : ¬(g ≥ 14188067) := by omega
    have : ¬(g ≥ 42564200) := by omega
    simp [*]
  by_cases h8 : g < 10641051
  · have : g ≥ 5573669 := by omega
    have : ¬(g ≥ 10641051) := by omega
    have : ¬(g ≥ 14188067) := by omega
    have : ¬(g ≥ 42564200) := by omega
    simp [*]
  by_cases h9 : g < 14188067
  · have : g ≥ 10641051 := by omega
    have : ¬(g ≥ 14188067) := by omega
    have : ¬(g ≥ 42564200) := by omega
    simp [*]
  by_cases h10 : g < 42564200
  · have : g ≥ 14188067 := by omega
    have : ¬(g ≥ 42564200) := by omega
    simp [*]
  · have : g ≥ 42564200 := by omega
    simp [*]

/-- Equivalence between generic table lookup (`applyTariff monthly2026`) and `monthlyIsr2026`. -/
theorem applyTariff_monthly_eq (g : Nat) :
    applyTariff monthly2026 g = monthlyIsr2026 g := by
  by_cases hg : g = 0
  · subst hg; rfl
  · unfold applyTariff
    simp only [hg, ↓reduceIte]
    exact selectBracket_monthly_eq g hg

/-- Subsidio para el Empleo 2026 income cap: `$11,492.66 MXN` (DOF 31-12-2025). -/
def subsidioTope2026 : Centavos := 1149266

/-- Monthly Subsidio para el Empleo Feb–Dec 2026: `15.02% × $3,566.22 = $535.65 MXN`. -/
def subsidioFebDec2026 : Centavos := 53565

/-- Monthly Subsidio para el Empleo Jan 2026 (Transitorio Segundo): `15.59% × $3,439.46 = $536.21 MXN`. -/
def subsidioJan2026 : Centavos := 53621

/-- Subsidio causado for monthly taxable income `g` (Feb–Dec 2026). -/
def subsidioCausado (g : Centavos) (subAmt : Centavos := subsidioFebDec2026) : Centavos :=
  if 0 < g ∧ g ≤ subsidioTope2026 then subAmt else 0

/-- Net ISR withheld after Subsidio para el Empleo (truncated at zero — no cash refund). -/
def netIsr (g : Centavos) (subAmt : Centavos := subsidioFebDec2026) : Centavos :=
  monthlyIsr2026 g - subsidioCausado g subAmt

/-- Monthly net pay after Art. 96 ISR + Subsidio para el Empleo (before IMSS). -/
def netPayAfterIsr (g : Centavos) (subAmt : Centavos := subsidioFebDec2026) : Centavos :=
  g - netIsr g subAmt

/-! ### Structural Soundness Theorems (Universal `∀`) -/

/-- Helper: check strictly increasing lower bounds and rates across a bracket list. -/
def strictlyOrderedBrackets : List Bracket → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
    (a.lower < b.lower) && (a.rateBps < b.rateBps) && strictlyOrderedBrackets (b :: rest)

/-- All 11 monthly 2026 brackets have strictly increasing lower limits and marginal rates (1.92%–35%). -/
theorem monthly2026_brackets_strictly_ordered :
    strictlyOrderedBrackets monthly2026 = true := by decide

/-- All 11 annual 2026 brackets have strictly increasing lower limits and marginal rates (1.92%–35%). -/
theorem annual2026_brackets_strictly_ordered :
    strictlyOrderedBrackets annual2026 = true := by decide

/-- For EVERY monthly gross income `g : Nat`, Art. 96 ISR never exceeds gross income. -/
theorem monthly_isr_le_income (g : Nat) :
    monthlyIsr2026 g ≤ g := by
  unfold monthlyIsr2026
  repeat' (split; try omega)
  all_goals omega

/-- For EVERY annual gross income `g : Nat`, Art. 152 ISR never exceeds gross income. -/
theorem annual_isr_le_income (g : Nat) :
    annualIsr2026 g ≤ g := by
  unfold annualIsr2026
  repeat' (split; try omega)
  all_goals omega

/-- Within ANY single bracket (rate < 100%), net pay after Art. 96 ISR is monotonically non-decreasing. -/
theorem net_monotone_within_bracket (b : Bracket) (hRate : b.rateBps ≤ 10000)
    (g₁ g₂ : Nat) (hLo : b.lower ≤ g₁) (hLe : g₁ ≤ g₂) :
    g₁ - evalBracket b g₁ ≤ g₂ - evalBracket b g₂ := by
  unfold evalBracket
  have hDiff : (g₂ - b.lower) * b.rateBps ≤ (g₁ - b.lower) * b.rateBps + (g₂ - g₁) * 10000 := by
    have h1 : g₂ - b.lower = (g₁ - b.lower) + (g₂ - g₁) := by omega
    rw [h1, Nat.add_mul]
    have h2 : (g₂ - g₁) * b.rateBps ≤ (g₂ - g₁) * 10000 := Nat.mul_le_mul_left _ hRate
    omega
  omega

/-! ### Subsidio para el Empleo 2026: Zero-Tax Band, Cliff & Dead Zone -/

/-- Exact effective zero-tax band (Feb–Dec 2026, half-up rounding):
    `∀ g ≤ $8,222.79`, `netIsr = 0`; and `∀ g ≥ $8,222.80`, `netIsr > 0`. -/
theorem subsidio_zero_tax_band_feb_dec (g : Nat) :
    (g ≤ 822279 → netIsr g = 0) ∧ (g ≥ 822280 → netIsr g > 0) := by
  constructor
  · intro h
    by_cases h0 : g = 0
    · subst h0; decide
    · unfold netIsr subsidioCausado subsidioTope2026 subsidioFebDec2026
      have hIn : 0 < g ∧ g ≤ 1149266 := by omega
      rw [ite_eq_left_iff.mpr (fun hn => absurd hIn hn)]
      unfold monthlyIsr2026
      rw [ite_eq_right_iff.mpr (fun he => absurd he h0)]
      split; · omega
      split; · omega
      split; · omega
      omega
  · intro h
    unfold netIsr subsidioCausado subsidioTope2026 subsidioFebDec2026
    have h0 : g ≠ 0 := by omega
    by_cases hSub : 0 < g ∧ g ≤ 1149266
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hSub hn)]
      unfold monthlyIsr2026
      rw [ite_eq_right_iff.mpr (fun he => absurd he h0)]
      split; · omega
      split; · omega
      split; · omega
      omega
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hSub), Nat.sub_zero]
      unfold monthlyIsr2026
      rw [ite_eq_right_iff.mpr (fun he => absurd he h0)]
      split; · omega
      split; · omega
      split; · omega
      split; · omega
      split; · omega
      split; · omega
      split; · omega
      split; · omega
      split; · omega
      split <;> omega

/-- **Constructive Cliff (Feb–Dec 2026):**
    A `$0.01 MXN` raise from `$11,492.66` to `$11,492.67` drops monthly net pay by **`-$535.64 MXN`**
    (`$11,136.89 → $10,601.25` under exact half-up rounding). -/
theorem subsidio_cliff_feb_dec_2026 :
    netPayAfterIsr 1149266 = 1113689 ∧
    netPayAfterIsr 1149267 = 1060125 ∧
    netPayAfterIsr 1149266 - netPayAfterIsr 1149267 = 53564 := by
  decide

/-- **Constructive Cliff (Jan 2026, Transitorio Segundo DOF 31-12-2025):**
    In January 2026 (`$536.21` subsidio), the same `$0.01` raise drops monthly net pay by **`-$536.20 MXN`**
    (`$11,137.45 → $10,601.25`). -/
theorem subsidio_cliff_jan_2026 :
    netPayAfterIsr 1149266 subsidioJan2026 = 1113745 ∧
    netPayAfterIsr 1149267 subsidioJan2026 = 1060125 ∧
    netPayAfterIsr 1149266 subsidioJan2026 - netPayAfterIsr 1149267 subsidioJan2026 = 53620 := by
  decide

/-- **Universal Dead-Zone Theorem (Feb–Dec 2026):**
    1. For EVERY gross salary in the `$601.03` dead zone `[$11,492.67, $12,093.69]`,
       net pay is strictly LESS than earning `$11,492.66`.
    2. At `$12,093.70` (exact break-even), net pay recovers to `$11,136.89`.
    3. For EVERY gross salary `≥ $12,093.70`, net pay is `≥ $11,136.89`. -/
theorem subsidio_dead_zone_2026 (g : Nat) :
    (1149267 ≤ g ∧ g ≤ 1209369 → netPayAfterIsr g < netPayAfterIsr 1149266) ∧
    (netPayAfterIsr 1209370 = 1113689) ∧
    (g ≥ 1209370 → netPayAfterIsr g ≥ netPayAfterIsr 1149266) := by
  have hTop : netPayAfterIsr 1149266 = 1113689 := by decide
  rw [hTop]
  refine ⟨?_, by decide, ?_⟩
  · intro ⟨h1, h2⟩
    unfold netPayAfterIsr netIsr subsidioCausado monthlyIsr2026 subsidioTope2026 subsidioFebDec2026
    have hGt : ¬ (0 < g ∧ g ≤ 1149266) := by omega
    have h0 : g ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun hp => absurd hp hGt), Nat.sub_zero,
        ite_eq_right_iff.mpr (fun he => absurd he h0)]
    repeat' (split; try omega)
    all_goals omega
  · intro h
    unfold netPayAfterIsr netIsr subsidioCausado monthlyIsr2026 subsidioTope2026 subsidioFebDec2026
    have hGt : ¬ (0 < g ∧ g ≤ 1149266) := by omega
    have h0 : g ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun hp => absurd hp hGt), Nat.sub_zero,
        ite_eq_right_iff.mpr (fun he => absurd he h0)]
    repeat' (split; try omega)
    all_goals omega

/-! ### RMF 2026 Bracket 9 → 10 Rounding Divergence & Global Pure-ISR Monotonicity -/

/-- **Truncation vs. Half-Up Discovery at Bracket 9 → 10 (`$141,880.66 → $141,880.67`):**
    1. Under floor/truncation (`(num) / 10000`), SAT's published 2-decimal `cuota fija` on Bracket 10
       (`$37,009.69` vs `$37,009.678` exact) creates a `-$0.01` net-pay cliff (`$104,870.99 → $104,870.98`).
    2. Under Fiscalisto's exact half-up rounding (`(num + 5000) / 10000`), `$37,009.678` rounds to
       `$37,009.68`, turning the cliff into a flat `$0.00` plateau (`$104,870.98 → $104,870.98`)! -/
theorem rmf_2026_bracket9_10_truncation_vs_halfup :
    let truncIsrAtB9End := ((14188066 - 10641051) * 3200 + 25659230000) / 10000
    (14188066 - truncIsrAtB9End = 10487099 ∧
     14188067 - monthlyIsr2026 14188067 = 10487098) ∧
    (14188066 - monthlyIsr2026 14188066 = 10487098 ∧
     14188067 - monthlyIsr2026 14188067 = 10487098) := by
  decide

/-- Pure Art. 96 net pay under Fiscalisto's half-up rounding is non-decreasing across ALL 10
    monthly bracket boundaries (zero micro-cliffs!). -/
theorem rmf_2026_all_10_boundaries_monotone :
    (84459    - monthlyIsr2026 84459    ≤ 84460    - monthlyIsr2026 84460) ∧
    (716851   - monthlyIsr2026 716851   ≤ 716852   - monthlyIsr2026 716852) ∧
    (1259802  - monthlyIsr2026 1259802  ≤ 1259803  - monthlyIsr2026 1259803) ∧
    (1464464  - monthlyIsr2026 1464464  ≤ 1464465  - monthlyIsr2026 1464465) ∧
    (1753364  - monthlyIsr2026 1753364  ≤ 1753365  - monthlyIsr2026 1753365) ∧
    (3536283  - monthlyIsr2026 3536283  ≤ 3536284  - monthlyIsr2026 3536284) ∧
    (5573668  - monthlyIsr2026 5573668  ≤ 5573669  - monthlyIsr2026 5573669) ∧
    (10641050 - monthlyIsr2026 10641050 ≤ 10641051 - monthlyIsr2026 10641051) ∧
    (14188066 - monthlyIsr2026 14188066 ≤ 14188067 - monthlyIsr2026 14188067) ∧
    (42564199 - monthlyIsr2026 42564199 ≤ 42564200 - monthlyIsr2026 42564200) := by
  decide

end Fiscalisto.Isr2026
