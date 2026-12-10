# Leyes Fiscales y Laborales de México en Lean 4

Verificación formal en **Lean 4.36.0** (sin Mathlib, `0 sorry`, `0 native_decide`, `0` axiomas personalizados) de **180 textos legales oficiales vigentes en México** (leyes federales, reglamentos SAT/IMSS/INFONAVIT/IEPS/Antilavado/LFEA y los **32 estados** con Ley de Hacienda + Código Fiscal) y sus fórmulas de impuestos, nómina, IMSS, CFDI 4.0 y contabilidad.

- **Estudio interactivo y calculadoras:** https://fiscalisto.com/verificacion-formal
- **Alcance:** 16 módulos · 105 teoremas verificados por el kernel de Lean 4 en segundos (`Audit.lean` incluye `#print axioms`).

## Cómo verificarlo en su computadora

Requisitos: [elan](https://github.com/leanprover/elan) (instala Lean 4.36.0 automáticamente usando `lean-toolchain`).

```bash
git clone https://github.com/fiscalisto/leyes-mexico-lean.git
cd leyes-mexico-lean
lake build
lake env lean Audit.lean   # verifica #print axioms en cada teorema
```

Al no depender de Mathlib, `lake build` compila y verifica todos los teoremas en unos segundos.

## Hallazgos principales probados al centavo

| Hallazgo | Ley | Resultado demostrado en Lean 4 |
| --- | --- | --- |
| Zona muerta Frontera Norte 2026 | LISR Art. 96 + LSS | Subir `$0.01/día` sobre el salario mínimo recorta el sueldo neto en **`−$1,487.61/mes`** |
| Zona muerta Subsidio al Empleo 2026 | Decreto Subsidio | Subir `$0.01` sobre `$11,492.66/mes` recorta el neto en **`−$535.64/mes`** |
| Reforma LISR 2027 (tope `$50M`) | LISR Art. 78-C | Rebasar `$50,000,000` por `$0.01` dispara **`+$750,000`** de ISR inmediato |
| 12 de 32 estados en Salario Mínimo | Leyes de Hacienda | Tabasco Art. 97 mezcla UMA y DSMGV en la misma tabla (**`+186.5%`**); CDMX Art. 504 (**`$79,092`**) |
| IMSS Patronal CEAV 2023–2030 | LSS Art. 168 | Subir `$0.01/día` sobre el mínimo dispara **`+$289.04` a `+$974.19/mes`** de CEAV patronal (2026–2030); cruzar `4.00 UMAs` sube **`+$128.40` / `+$256.52`**; **3 bandas (`1.01–2.50 UMAs`)** son inalcanzables |
| Prima de antigüedad (renuncia) | LFT Art. 162 fr. III | 14 años = **`$0.00`**; 15 años = hasta **`$113,414.40`** (General) / **`$158,713.20`** (Frontera) |
| Aguinaldo salario mínimo vs. 30 UMAs | LISR Art. 93 fr. XIV | 15 días de SMG (`$4,725.60`) ya superan la exención de 30 UMAs (`$3,519.30`) por **`$1,206.30`** |
| Deducciones anuales apiladas | LISR Arts. 151, 185 | Combinar las 4 bolsas independientes desbloquea hasta **`$604,446.40`** deducibles en 2026 |
| Jornada 40 horas (2026–2030) | LFT Art. 68 vs. Transitorio | Contradicción exacta en 2028–2029 (9h vs. 10h/11h dobles) y convergencia universal en 2030 |
| Partida doble y Pagos 2.0 | Anexo 20 / 24 | Conservación inductiva `∑ Cargos = ∑ Abonos` y prorrateo exacto `BaseDR` |

## Módulos incluidos

1. `Fiscalisto/Isr2026.lean` — Tarifa ISR 2026 (Anexo 8 RMF) y Subsidio al Empleo
2. `Fiscalisto/PayrollImss2026.lean` — Nómina 2026, IMSS obrero y caídas de Salario Mínimo
3. `Fiscalisto/ResicoAndSavings.lean` — Saltos RESICO 2026–2027 y conservación NIF C-5
4. `Fiscalisto/DividendsAndCufin.lean` — Dividendos, CUFIN 2013 vs. 2014+, piramidación `1.4286`
5. `Fiscalisto/CorporatePmAndCu.lean` — Coeficiente de utilidad (240%) y Reforma 2027 (`$50M`)
6. `Fiscalisto/RegimesAndShields.lean` — Deducciones `$604,446`, Arrendamiento 35% y Plataformas (`36%`)
7. `Fiscalisto/AguinaldoFiniquito.lean` — Aguinaldo Art. 174 vs. 96, prima de antigüedad 14 vs. 15 años, PTU
8. `Fiscalisto/IvaAndRecargos.lean` — Retención 2/3 IVA, prorrateo mixto y recargos SAT `2.07%/mes`
9. `Fiscalisto/ImssPatron2030.lean` — Escala CEAV 2023–2030, salto 4 UMAs y 3 bandas vacías
10. `Fiscalisto/CorporateCompliance.lean` — Nómina exenta 47%/53%, Franja Fronteriza y Antilavado
11. `Fiscalisto/AccountingAndRep.lean` — Partida doble y Complemento de Pago 2.0
12. `Fiscalisto/CfdiRounding.lean` — Tolerancia CFDI 4.0 Anexo 20 y factura global
13. `Fiscalisto/JornadaAndLabor2027.lean` — Reforma 40 horas (2026–2030) y Vacaciones Dignas
14. `Fiscalisto/CorpusAudit.lean` — Auditoría formal de 180 textos oficiales, RISAT Art. 12 fr. XLV y los 32 estados
15. `Fiscalisto/ReformasVerificadas.lean` — Propuestas legislativas verificadas (cero zonas muertas, monotonicidad `∀ a ≤ b`)
16. `Fiscalisto/ErrorDeSaltoScjn.lean` — Doctrina SCJN de «error de salto» (P./J. 90/99 y 109/99): 4 violaciones activas y cumplimiento universal de propuestas marginales
17. `Audit.lean` — Verificación pública `#print axioms` sobre el kernel de Lean 4

## Licencia

MIT. Publicado por [Fiscalisto](https://fiscalisto.com).
