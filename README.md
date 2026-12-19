# Teorema #6 de MILO — Cierre de Ejes Mixtos con Hipótesis Explícitas (`ejes_mixtos_con_hipotesis_explicitas`)

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia ([cuadradosmagicos3x3.com](https://cuadradosmagicos3x3.com/))  
**Fecha / Date:** 19 de diciembre de 2026 (hora local de Honda, Tolima)  
**Ubicación en MILO / Location in MILO:** Índice Maestro `#6`, Sección `N1--N2 / Base`, fuente original `FORMAL/AuditoriaPrecisionesNivel2.lean` (líneas 31--47)  
**Verificación formal / Formal verification:** Lean 4.36.0 + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar) + verificación aritmética exacta en SymPy.

---

## Español

### Descripción científica

El **Teorema `#6` de MILO** (`ejes_mixtos_con_hipotesis_explicitas`) formaliza el mecanismo de cierre por dicotomía lineal en el bloque de ejes mixtos del Nivel 2 ($N_2$) dentro del problema del cuadrado mágico $3\times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, ocho sumas mágicas iguales y primitividad).

Dada la ecuación de ejes mixtos
$$X + Y + W = \tau (X - Y), \qquad \tau \in \{1, -1\},$$
el teorema demuestra que el sistema se escinde de manera exacta en dos ramas lineales excluyentes:

1. **Rama $\tau = 1$:** fuerza $W = -2Y$ y la identidad $X + Y - W = X + 3Y$, bajo la cual un divisor no unitario $q \mid (X + 3Y)$ con implicación $q \mid R$ y coprimalidad $\mathrm{IsCoprime}(q, R)$ cierra la rama por contradicción.
2. **Rama $\tau = -1$:** fuerza $W = -2X$, bajo la cual un divisor no unitario $f \mid W$ coprimo con $W$ ($\mathrm{IsCoprime}(f, W)$) cierra la rama por contradicción.

Además del extracto puro del Teorema `#6`, el archivo verificado `Teorema6EjesMixtosVerificado.lean` incorpora cuatro motores estructurales y un teorema maestro:

- **Motor 1 (`dicotomia_ejes_mixtos_exacta`):** equivalencia bicondicional exacta de la dicotomía, paridad forzada $2 \mid W$ y anulación algebraica $(W + 2X)(W + 2Y) = 0$.
- **Motor 2 (`coprime_dvd_not_unit` y `descarga_coprimalidad_ejes_mixtos`):** descarga de las hipótesis abstractas de contradicción (`hfila1`, `hfila2`) directamente desde la coprimalidad en $\mathbb{Z}$.
- **Motor 3 (`no_unidad_en_Z_y_cota_2`):** caracterización elemental de unidades en $\mathbb{Z}$ ($\mathrm{IsUnit}(a) \iff a = 1 \lor a = -1$) y de no-unidades ($\neg \mathrm{IsUnit}(a) \iff a = 0 \lor a \le -2 \lor a \ge 2$).
- **Motor 4 (`necesidad_hipotesis_ejes_mixtos_6`):** testigos enteros exactos que demuestran la necesidad estricta de $\tau \in \{1, -1\}$, $\neg \mathrm{IsUnit}(q)$ y $\mathrm{IsCoprime}(f, W)$.
- **Teorema Maestro (`teorema_6_maestro`):** integración formal completa de todos los motores.

### Delimitación honesta del alcance

Este paquete certifica de forma incondicional el cierre del mecanismo de ejes mixtos del Nivel 2 (`ejes_mixtos_con_hipotesis_explicitas`), su descarga de coprimalidad y la necesidad de sus hipótesis. No resuelve por sí solo el cierre global de $N_3$ ni el problema abierto $9/9$ estrictamente positivo para centros con $\omega(E) \ge 4$.

### Contenido del paquete (12 archivos)

1. `Articulo_Cientifico_Teorema_6.pdf` — Artículo científico compilado en PDF.
2. `Articulo_Cientifico_Teorema_6.tex` — Fuente LaTeX del artículo científico.
3. `Demostracion_Completa_Teorema_6.pdf` — Demostración completa autocontenida en PDF.
4. `Demostracion_Completa_Teorema_6.tex` — Fuente LaTeX de la demostración completa.
5. `README.md` — Documentación científica bilingüe (este archivo).
6. `Teorema6EjesMixtos.lean` — Extracto puro en Lean 4 del Teorema `#6`.
7. `Teorema6EjesMixtosVerificado.lean` — Objetivo Lake con los cuatro motores estructurales y el Teorema Maestro.
8. `VERIFICACION_FINAL_LEAN.txt` — Acta de verificación formal y auditoría de axiomas.
9. `verificacion_lean_registro.txt` — Registro literal de la compilación serial en Lean 4.36.0.
10. `lakefile.lean` — Configuración del paquete Lake `Teorema6EjesMixtos`.
11. `lake-manifest.json` — Manifiesto de dependencias fijado a Mathlib `v4.36.0`.
12. `lean-toolchain` — Cadena de herramientas `leanprover/lean4:v4.36.0`.

---

## English

### Scientific Overview

**Theorem `#6` of MILO** (`ejes_mixtos_con_hipotesis_explicitas`) formalizes the linear-dichotomy closure mechanism for mixed axes at Level 2 ($N_2$) in the strictly positive $3\times 3$ magic square of squares problem ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, eight equal magic sums, and primitivity).

Given the mixed-axis equation
$$X + Y + W = \tau (X - Y), \qquad \tau \in \{1, -1\},$$
the theorem establishes an exact split into two mutually exclusive linear branches:

1. **Branch $\tau = 1$:** forces $W = -2Y$ and $X + Y - W = X + 3Y$, closed by contradiction via a non-unit divisor $q \mid (X + 3Y)$ with $q \mid R$ and $\mathrm{IsCoprime}(q, R)$.
2. **Branch $\tau = -1$:** forces $W = -2X$, closed by contradiction via a non-unit divisor $f \mid W$ satisfying $\mathrm{IsCoprime}(f, W)$.

Beyond the pure extract in `Teorema6EjesMixtos.lean`, the verified module `Teorema6EjesMixtosVerificado.lean` proves four structural engines and a master theorem: exact biconditional dichotomy with forced parity $2 \mid W$ and $(W + 2X)(W + 2Y) = 0$; direct discharge of abstract contradiction hypotheses from coprimality in $\mathbb{Z}$; elementary characterization of non-units in $\mathbb{Z}$; and exact integer witnesses establishing strict necessity of $\tau \in \{1, -1\}$, $\neg \mathrm{IsUnit}(q)$, and $\mathrm{IsCoprime}(f, W)$.

### Honest Scope Delimitation

This package unconditionally certifies the mixed-axis closure mechanism at Level 2 (`ejes_mixtos_con_hipotesis_explicitas`), its coprimality discharge, and hypothesis necessity. It does not by itself close $N_3$ globally or resolve the general strictly positive $9/9$ problem for centers with $\omega(E) \ge 4$.

### Verification

- **Lean 4.36.0 + Mathlib:** serial compilation (`LEAN_NUM_THREADS=1`, `-j 1`), `EXIT_CODE_1 = 0`, `EXIT_CODE_2 = 0`, `0` errors, `0` warnings, `0 sorry`, `0 sorryAx`, no `native_decide`, standard axioms only (`[propext]`, `[propext, Quot.sound]`, and `[propext, Classical.choice, Quot.sound]`).
- **SymPy:** exact symbolic and arithmetic verification of the dichotomy, polynomial factorization, necessity witnesses, and bounded integer check over 882 triples (`TEOREMA_6_SYMPY_OK`).
