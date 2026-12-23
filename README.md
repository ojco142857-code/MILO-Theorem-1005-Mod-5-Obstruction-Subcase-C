# Teorema #1005 de MILO — Obstrucción cuadrática módulo 5 en Subcaso C (`obstruccion_mod5_subcaso_C`)

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia ([cuadradosmagicos3x3.com](https://cuadradosmagicos3x3.com/))  
**Fuente en MILO / MILO source:** `FORMAL_N3/FiltroCuarticoSubcasoC_8_56.lean` (líneas 89–103, Sección 8.56)  
**Verificación formal / Formal verification:** Lean 4.36.0 + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar `[propext, Classical.choice, Quot.sound]` / `[propext]`) + SymPy 1.14.0 (`ALL_OK`).

---

## Español — Enunciado y alcance

Dentro del programa MILO sobre el cuadrado mágico $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, nueve entradas distintas y primitivas, ocho sumas mágicas iguales), el **Teorema #1005 (`obstruccion_mod5_subcaso_C`, Sección 8.56)** certifica la obstrucción cuadrática universal módulo $5$ sobre la forma binaria $g^2 - 8 K_A^2$ del Subcaso C ($c_{\mathrm{par}} = 2$ en Nivel 3, $N_3$):

> **Teorema #1005 (`CuadradosMagicos3x3.Nivel3.Seccion8_56.obstruccion_mod5_subcaso_C`).** Para cualesquiera $g, K_A \in \mathbb{Z}$, si $5 \mid (g^2 - 8 K_A^2)$, entonces necesariamente $5 \mid g$ y $5 \mid K_A$.

### Motores estructurales certificados en este paquete

1. **`salto_25_subcaso_C_1005`:** salto automático a $25 \mid (g^2 - 8 K_A^2)$ con reducción exacta $(g_1, K_1)$, prohibiendo la valoración $5$-ádica $1$.
2. **`exclusion_coprimos_mod5_1005`:** exclusión incondicional $5 \nmid (g^2 - 8 K_A^2)$ para toda pareja coprima $(g, K_A)$.
3. **`puente_rama_par_subcaso_C_1005`:** puente directo a la cuártica de la rama par de la Sección 8.56: si $\gcd(w, v) = 1$, entonces $5 \nmid ((v^2 - 7w^2)^2 + 32w^4)$.
4. **`descenso_nulo_y_residuo_mod5_1005`:** no cuadraticidad de $2, 3 \pmod 5$ y descenso infinito $5$-ádico probando $g^2 - 8 K_A^2 = 0 \implies g = 0 \land K_A = 0$.
5. **`contraste_primos_y_necesidad_1005`:** contraste exacto con primos $p \in \{7, 17, 23\}$ ($\left(\frac{8}{p}\right) = +1$) y con el coeficiente $9$.
6. **`teorema_1005_maestro`:** unifica `#1005` con sus motores estructurales.

**Delimitación honesta:** este resultado descarta incondicionalmente el primo $5$ en toda representación primitiva de $g^2 - 8 K_A^2$ y de la cuártica par del Subcaso C; no cierra por sí solo $c_{\mathrm{par}} = 2$, el cierre global de $N_3$ ni el problema $9/9$ para $\omega(E) \ge 4$.

---

## English — Statement and Scope

Within the MILO research program on the $3 \times 3$ magic square of nine strictly positive distinct primitive perfect squares ($+z^2 > 0$, eight equal magic sums), **Theorem #1005 (`obstruccion_mod5_subcaso_C`, Section 8.56)** establishes the universal modulo-$5$ quadratic obstruction for the binary form $g^2 - 8 K_A^2$ arising in Subcase C ($c_{\mathrm{par}} = 2$ in Level 3, $N_3$):

> **Theorem #1005 (`CuadradosMagicos3x3.Nivel3.Seccion8_56.obstruccion_mod5_subcaso_C`).** For all $g, K_A \in \mathbb{Z}$, if $5 \mid (g^2 - 8 K_A^2)$, then necessarily $5 \mid g$ and $5 \mid K_A$.

In addition to the pure extract (`Teorema1005ObstruccionMod5SubcasoC.lean`), the Lake target `Teorema1005ObstruccionMod5SubcasoCVerificado.lean` certifies five structural extensions: automatic jump to $25 \mid (g^2 - 8 K_A^2)$; unconditional exclusion for coprime pairs; direct bridge to the even-branch quartic $(v^2 - 7w^2)^2 + 32w^4$; $5$-adic infinite descent for $g^2 = 8 K_A^2$; and exact contrast witnesses for primes $p \equiv \pm 1 \pmod 8$ ($p = 7, 17, 23$) and coefficient $9$.

**Honest scope:** this result rules out the prime $5$ for all primitive representations of $g^2 - 8 K_A^2$ and the even-branch quartic in Subcase C; it does not by itself close $c_{\mathrm{par}} = 2$, Level 3 ($N_3$), or the general $9/9$ problem for $\omega(E) \ge 4$.

---

## Contenido del paquete / Package Contents (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_1005.pdf` / `Articulo_Cientifico_Teorema_1005.tex`
2. `Demostracion_Completa_Teorema_1005.pdf` / `Demostracion_Completa_Teorema_1005.tex`
3. `README.md`
4. `Teorema1005ObstruccionMod5SubcasoC.lean`
5. `Teorema1005ObstruccionMod5SubcasoCVerificado.lean`
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`
9. `lake-manifest.json`
10. `lean-toolchain`
