import Fiscalisto

/-!
# Audit.lean — Automated Axiom & Trust-Minimization Gate (`#print axioms`)

Run `lake env lean Audit.lean` to inspect the exact axioms used by Fiscalisto's core
theorems across every Mexican tax, labor, corporate, accounting, and SCJN module.

Expected output: ONLY standard Lean kernel foundations (`propext`, `Quot.sound`) or
`no axioms` — NEVER `sorryAx`, NEVER `Lean.ofReduceBool` (`native_decide`), NEVER custom axioms.
-/

-- 1. ISR 2026 & Subsidio al Empleo
#print axioms Fiscalisto.Isr2026.subsidio_cliff_feb_dec_2026

-- 2. Payroll + IMSS Minimum Wage Cliffs
#print axioms Fiscalisto.PayrollImss2026.min_wage_cliff_frontera_2026
#print axioms Fiscalisto.PayrollImss2026.min_wage_cliff_general_2026

-- 3. RESICO & Corporate 2027 ($50M Art. 78-C)
#print axioms Fiscalisto.ResicoAndSavings.resico_annual_all_four_tier_cliffs
#print axioms Fiscalisto.CorporatePmAndCu.reforma_2027_art78c_50m_cliff

-- 4. IMSS Employer CEAV 2023–2030 & +$0.01 Minimum-Wage Shocks
#print axioms Fiscalisto.ImssPatron2030.cyv_strictly_rises_2023_to_2026_to_2030
#print axioms Fiscalisto.ImssPatron2030.smg_plus_one_cent_employer_ceav_shock_2026_2030

-- 5. Aguinaldo, Prima de Antigüedad & Jornada 40h
#print axioms Fiscalisto.AguinaldoFiniquito.prima_antiguedad_14_vs_15_cliff_2026
#print axioms Fiscalisto.JornadaAndLabor2027.jornada_converges_in_2030

-- 6. Accounting Double-Entry & CFDI 4.0 Rounding
#print axioms Fiscalisto.AccountingAndRep.double_entry_posting_preserves_balance
#print axioms Fiscalisto.CfdiRounding.cfdi_total_balance_conservation

-- 7. Corpus Audit (122+ Official Laws & 32 States)
#print axioms Fiscalisto.CorpusAudit.state_corpus_aggregates_verified
#print axioms Fiscalisto.CorpusAudit.all_confirmed_citations_target_repealed

-- 8. SCJN Constitutional «Error de Salto» & Verified Legislative Reforms
#print axioms Fiscalisto.ErrorDeSaltoScjn.scjn_error_de_salto_subsidio_2026
#print axioms Fiscalisto.ErrorDeSaltoScjn.scjn_error_de_salto_art78c_2027
#print axioms Fiscalisto.ErrorDeSaltoScjn.scjn_no_error_de_salto_resico_reforma
#print axioms Fiscalisto.ErrorDeSaltoScjn.scjn_no_error_de_salto_subsidio_reforma
#print axioms Fiscalisto.ReformasVerificadas.resico_reforma_marginal_monotona
