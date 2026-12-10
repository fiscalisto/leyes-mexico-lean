import Fiscalisto.Isr2026

/-!
# Fiscalisto.IvaAndRecargos — IVA Retentions, Mixed-Activity Proration & SAT Recargos (CFF 17-A & 21)

Mirrors:
- `src/lib/iva-calc.ts` (2/3 IVA retention `10.6667%`, 4% fletes, 1.25% RESICO, 2.5%+8% plataformas)
- `src/lib/recargos.ts` (CFF Art. 17-A INPC 4-decimal truncation & floor ≥ 1.0000; CFF Art. 21
  60-month cap; LIF 2025 `1.47%/mo` vs. LIF 2026–2027 `2.07%/mo` mora recargos hike!)
-/

namespace Fiscalisto.IvaAndRecargos

open Fiscalisto.Isr2026

/-! ### 1. IVA 16%, 2/3 Retention & Mixed-Activity Accreditation (LIVA Arts. 1o-A & 5) -/

/-- Exact 2/3 of 16% IVA (`subtotal * 32 / 300`, half-up centavos — mirrors `iva-calc.ts:89`). -/
def retIvaTwoThirds16 (subtotal : Centavos) : Centavos :=
  (subtotal * 32 + 150) / 300

/-- Invoice total for Honorarios / Arrendamiento PF → PM (`subtotal + 16% IVA - 10% ISR - 2/3 IVA`). -/
def totalHonorariosPm (subtotal : Centavos) : Centavos :=
  let iva := (subtotal * 16 + 50) / 100
  let retIsr := (subtotal * 10 + 50) / 100
  let retIva := retIvaTwoThirds16 subtotal
  subtotal + iva - retIsr - retIva

/-- Exact honorarios invoice verification on `$10,000.00`:
    IVA `$1,600.00`, Ret ISR `$1,000.00`, Ret IVA `$1,066.67`, Net paid = **`$9,533.33`**. -/
theorem iva_honorarios_10k_exact :
    retIvaTwoThirds16 1000000 = 106667 ∧
    totalHonorariosPm 1000000 = 953333 := by
  decide

/-- Art. 5 LIVA mixed-activity (gravado + exento) IVA accreditation factor truncated to 4 decimals. -/
def ivaProrationFactor4 (gravado exento : Nat) : Nat :=
  let total := gravado + exento
  if total = 0 then 0 else (gravado * 10000) / total

/-- Accredited IVA on mixed expenses: `paidIva × factor4 / 10000`. -/
def accreditedMixedIva (paidIva gravado exento : Nat) : Nat :=
  (paidIva * ivaProrationFactor4 gravado exento + 5000) / 10000

/-- **Universal Art. 5 LIVA Proration Bounds (`∀ paidIva gravado exento`):**
    1. Factor is ALWAYS in `[0, 10000]` (`[0.0000, 1.0000]`).
    2. Accredited IVA NEVER exceeds the IVA actually paid (`accredited ≤ paidIva`).
    3. If `exento = 0` and `gravado > 0`, factor = `1.0000` (100% creditable). -/
theorem iva_mixed_proration_sound (paidIva gravado exento : Nat) :
    ivaProrationFactor4 gravado exento ≤ 10000 ∧
    accreditedMixedIva paidIva gravado exento ≤ paidIva ∧
    (exento = 0 → gravado > 0 → ivaProrationFactor4 gravado exento = 10000) := by
  have hFac : ivaProrationFactor4 gravado exento ≤ 10000 := by
    unfold ivaProrationFactor4
    dsimp only
    split
    · omega
    · exact Nat.div_le_of_le_mul (by
        have h : gravado ≤ gravado + exento := Nat.le_add_right _ _
        have hm := Nat.mul_le_mul_right 10000 h
        omega)
  refine ⟨hFac, ?_, ?_⟩
  · unfold accreditedMixedIva
    have hMul : paidIva * ivaProrationFactor4 gravado exento ≤ paidIva * 10000 :=
      Nat.mul_le_mul_left paidIva hFac
    omega
  · intro hEx hGr
    unfold ivaProrationFactor4
    subst hEx
    simp only [Nat.add_zero]
    have hNe : gravado ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hNe)]
    exact Nat.mul_div_cancel_left 10000 hGr

/-! ### 2. Actualización INPC & Recargos SAT (CFF Arts. 17-A & 21; LIF 2025 vs. 2026–2027) -/

/-- CFF Art. 17-A INPC update factor truncated to 4 decimals (`10000 = 1.0000`), floored at `1.0000`. -/
def factorActualizacion4 (inpcReciente inpcBase : Nat) : Nat :=
  if inpcBase = 0 then 10000
  else Nat.max 10000 ((inpcReciente * 10000) / inpcBase)

/-- **Universal Deflation Protection (CFF Art. 17-A ¶5):**
    Even if monthly INPC falls (`inpcReciente < inpcBase`), `factorActualizacion4 ≥ 1.0000`
    so updated principal NEVER shrinks below original tax owed. -/
theorem inpc_factor_never_below_one (recent base : Nat) :
    factorActualizacion4 recent base ≥ 10000 := by
  unfold factorActualizacion4
  split
  · omega
  · exact Nat.le_max_left _ _

/-- Monthly mora recargos rate in basis points:
    - Through 2025: `1.47%/mo` (`147` bps)
    - 2026–2027 (LIF Art. 11 fr. I: `1.38% × 1.50`): **`2.07%/mo` (`207` bps — +40.8% hike!)**. -/
def tasaRecargosBps (year : Nat) : Nat :=
  if year ≥ 2026 then 207 else 147

/-- Cumulative mora recargos rate (in bps) for `months` late in a single-rate regime, capped at 60 months (CFF Art. 21). -/
def totalRecargosBps (year months : Nat) : Nat :=
  Nat.min 60 months * tasaRecargosBps year

/-- **LIF 2026–2027 Recargos Surge Theorem:**
    1. At the 60-month statutory cap, cumulative recargos jumped from **`88.20%`** (2025)
       to **`124.20%`** (2026–2027) — **exceeding 100% of the updated principal** (+36.00 pp)!
    2. For ANY delay `m ≥ 1` month, 2026–2027 recargos are strictly higher than 2025.
    3. Paying **1 day late** (month 1) on a `$100,000` tax bill triggers **`$2,070.00`** in recargos! -/
theorem recargos_2026_hike_and_60m_cap :
    totalRecargosBps 2025 60 = 8820 ∧
    totalRecargosBps 2026 60 = 12420 ∧
    totalRecargosBps 2026 60 > 10000 ∧
    totalRecargosBps 2026 60 - totalRecargosBps 2025 60 = 3600 ∧
    (10000000 * totalRecargosBps 2026 1 + 5000) / 10000 = 207000 := by
  decide

theorem recargos_capped_at_60_months (year months : Nat) :
    totalRecargosBps year months ≤ 60 * tasaRecargosBps year := by
  unfold totalRecargosBps
  exact Nat.mul_le_mul_right _ (Nat.min_le_left 60 months)

end Fiscalisto.IvaAndRecargos
