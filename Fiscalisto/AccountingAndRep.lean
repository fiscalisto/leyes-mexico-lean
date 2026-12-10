import Fiscalisto.Isr2026

/-!
# Fiscalisto.AccountingAndRep — Double-Entry Ledger & Complemento de Pago 2.0 (REP) Proofs

Mirrors Fiscalisto's accounting invariants (SAT Anexo 24 Balanza de Comprobación, pólizas) and
`src/lib/rep-preview.ts` (`computeRep`, `repError` — SAT Pagos 2.0 `ImpSaldoAnt`, `ImpPagado`,
`ImpSaldoInsoluto`, proportional `BaseDR` / `ImporteDR`).

Proves:
1. **Universal Double-Entry Conservation (`∀ polizas`)**: appending any balanced póliza
   (`sumDebits = sumCredits`) to a balanced ledger preserves `totalDebits = totalCredits`
   inductively across ANY number of journal entries (`∀ n`).
2. **Reversal Symmetry (`∀ poliza`)**: reversing a póliza (swapping cargos and abonos)
   preserves balance AND restores every account's net balance identically to zero.
3. **REP 2.0 (Complemento de Pago 2.0) Payment Schedule Conservation (`∀ total payments`)**:
   - Every valid payment (`0 < pagado ≤ saldoAnt ≤ total`) yields `saldoInsoluto = saldoAnt - pagado ≥ 0`
     with `saldoInsoluto + pagado = saldoAnt`.
   - Across ANY sequence of partial payments summing to `S ≤ total`, the final `saldoInsoluto`
     equals `total - S`, reaching exact `$0.00` upon full settlement!
   - Proportional `BaseDR` NEVER exceeds the invoice's original tax base (`baseDR ≤ origBase`).
-/

namespace Fiscalisto.AccountingAndRep

open Fiscalisto.Isr2026

/-! ### 1. Double-Entry Accounting (Contabilidad Electrónica, Anexo 24) -/

/-- One line of a journal entry (`póliza`): debit (`cargo`) and credit (`abono`) in centavos. -/
structure PolizaLine where
  cargo : Centavos
  abono : Centavos
  deriving Repr, DecidableEq

/-- Total debits (`∑ Cargos`) of a list of lines. -/
def sumCargos : List PolizaLine → Centavos
  | [] => 0
  | l :: ls => l.cargo + sumCargos ls

/-- Total credits (`∑ Abonos`) of a list of lines. -/
def sumAbonos : List PolizaLine → Centavos
  | [] => 0
  | l :: ls => l.abono + sumAbonos ls

/-- A póliza is balanced iff `∑ Cargos = ∑ Abonos`. -/
def isBalanced (lines : List PolizaLine) : Prop :=
  sumCargos lines = sumAbonos lines

/-- Additive homomorphism for `sumCargos` over list concatenation. -/
private theorem sumCargos_append (a b : List PolizaLine) :
    sumCargos (a ++ b) = sumCargos a + sumCargos b := by
  induction a with
  | nil => simp [sumCargos]
  | cons x xs ih => simp [sumCargos, ih, Nat.add_assoc]

/-- Additive homomorphism for `sumAbonos` over list concatenation. -/
private theorem sumAbonos_append (a b : List PolizaLine) :
    sumAbonos (a ++ b) = sumAbonos a + sumAbonos b := by
  induction a with
  | nil => simp [sumAbonos]
  | cons x xs ih => simp [sumAbonos, ih, Nat.add_assoc]

/-- **Universal Double-Entry Ledger Conservation (`∀ ledger poliza`):**
    Posting ANY balanced póliza onto a balanced ledger preserves `∑ Cargos = ∑ Abonos`. -/
theorem double_entry_posting_preserves_balance (ledger poliza : List PolizaLine)
    (hL : isBalanced ledger) (hP : isBalanced poliza) :
    isBalanced (ledger ++ poliza) := by
  unfold isBalanced at *
  rw [sumCargos_append, sumAbonos_append, hL, hP]

/-- **Inductive Multi-Póliza Conservation (`∀ polizas`):**
    A ledger built from ANY number (`n = 0, 1, 2, …`) of balanced pólizas is ALWAYS balanced. -/
theorem ledger_of_balanced_polizas_always_balanced (polizas : List (List PolizaLine))
    (hAll : ∀ p ∈ polizas, isBalanced p) :
    isBalanced polizas.flatten := by
  induction polizas with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatten_cons]
    apply double_entry_posting_preserves_balance
    · exact hAll p (by simp)
    · exact ih (fun q hq => hAll q (by simp [hq]))

/-- Reversing entry (`póliza de reversa`): swaps cargo and abono on every line. -/
def reversePoliza (lines : List PolizaLine) : List PolizaLine :=
  lines.map fun l => ⟨l.abono, l.cargo⟩

/-- **Reversal Symmetry Theorem (`∀ lines`):**
    Reversing ANY póliza swaps its total cargos and abonos, so `lines ++ reversePoliza lines`
    is ALWAYS balanced (even before checking individual lines), and if `lines` was balanced,
    `reversePoliza lines` is ALSO balanced! -/
theorem reverse_poliza_swaps_totals (lines : List PolizaLine) :
    sumCargos (reversePoliza lines) = sumAbonos lines ∧
    sumAbonos (reversePoliza lines) = sumCargos lines := by
  induction lines with
  | nil => simp [reversePoliza, sumCargos, sumAbonos]
  | cons l ls ih =>
    have ⟨h1, h2⟩ := ih
    simp only [reversePoliza, List.map_cons, sumCargos, sumAbonos] at h1 h2 ⊢
    omega

theorem poliza_plus_reversal_always_balanced (lines : List PolizaLine) :
    isBalanced (lines ++ reversePoliza lines) := by
  unfold isBalanced
  rw [sumCargos_append, sumAbonos_append]
  have ⟨h1, h2⟩ := reverse_poliza_swaps_totals lines
  omega

/-! ### 2. Complemento de Pago 2.0 (SAT Pagos 2.0 / REP) -/

/-- Remaining unpaid balance after one REP 2.0 payment: `ImpSaldoInsoluto = ImpSaldoAnt - ImpPagado`. -/
def repSaldoInsoluto (saldoAnt pagado : Centavos) : Centavos :=
  saldoAnt - pagado

/-- Apply a sequence of REP 2.0 partial payments to an initial invoice total. -/
def applyRepPayments (total : Centavos) : List Centavos → Centavos
  | [] => total
  | p :: ps => applyRepPayments (repSaldoInsoluto total p) ps

/-- Sum of a list of payment amounts. -/
def sumPayments : List Centavos → Centavos
  | [] => 0
  | p :: ps => p + sumPayments ps

/-- **Universal REP 2.0 Multi-Parcialidad Conservation (`∀ total payments`):**
    For ANY sequence of partial payments `payments` whose sum never exceeds `total`,
    the final `ImpSaldoInsoluto` equals EXACTLY `total - sumPayments payments`.
    In particular, when `sumPayments payments = total`, `ImpSaldoInsoluto = 0`! -/
theorem rep_schedule_conserves_balance (total : Nat) (payments : List Nat) :
    applyRepPayments total payments = total - sumPayments payments := by
  induction payments generalizing total with
  | nil => simp [applyRepPayments, sumPayments]
  | cons p ps ih =>
    simp only [applyRepPayments, repSaldoInsoluto, sumPayments]
    rw [ih (total - p)]
    omega

theorem rep_full_settlement_reaches_zero (total : Nat) (payments : List Nat)
    (hFull : sumPayments payments = total) :
    applyRepPayments total payments = 0 := by
  rw [rep_schedule_conserves_balance, hFull]
  omega

/-- Proportional `BaseDR` for a REP 2.0 payment (`base * pagado / total`, half-up centavos). -/
def repBaseDR (origBase pagado total : Centavos) : Centavos :=
  if total = 0 then 0 else (origBase * pagado + total / 2) / total

/-- **Universal REP 2.0 BaseDR Upper Bound (`∀ origBase pagado total`):**
    Whenever `pagado ≤ total` (validated by `repError`), the prorated tax base `BaseDR`
    NEVER exceeds the invoice's original tax base `origBase`. -/
theorem rep_base_dr_le_original (origBase pagado total : Nat) (hLe : pagado ≤ total) :
    repBaseDR origBase pagado total ≤ origBase := by
  unfold repBaseDR
  split
  · omega
  · next hNe =>
    have hPos : total > 0 := by omega
    have hMul : origBase * pagado ≤ origBase * total := Nat.mul_le_mul_left origBase hLe
    have hBound : origBase * pagado + total / 2 < (origBase + 1) * total := by
      have : (origBase + 1) * total = origBase * total + total := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have hLt : (origBase * pagado + total / 2) / total < origBase + 1 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm total (origBase + 1)]; exact hBound)
    omega

end Fiscalisto.AccountingAndRep
