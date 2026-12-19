import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace CuadradosMagicos3x3.Teorema6

/--
Teorema #6 del Índice Maestro de MILO (`ejes_mixtos_con_hipotesis_explicitas`).
Versión integrada con los motores estructurales de dicotomía lineal, descarga de
coprimalidad en ℤ, caracterización de no-unidades y necesidad de hipótesis.
-/
theorem ejes_mixtos_con_hipotesis_explicitas (X Y W τ q R f : ℤ)
    (hτ : τ = 1 ∨ τ = -1) (he : X + Y + W = τ * (X - Y))
    (hfila1 : X + Y - W = X + 3 * Y → q ∣ X + 3 * Y →
      (q ∣ X + 3 * Y → q ∣ R) → IsCoprime q R → ¬ IsUnit q → False)
    (hqdiv : X + Y - W = X + 3 * Y → q ∣ X + 3 * Y)
    (hqimp : X + Y - W = X + 3 * Y → q ∣ X + 3 * Y → q ∣ R)
    (hqcop : IsCoprime q R) (hqu : ¬ IsUnit q)
    (hfila2 : W = -2 * X → f ∣ W → IsCoprime f W → ¬ IsUnit f → False)
    (hfdiv : W = -2 * X → f ∣ W) (hfcop : W = -2 * X → IsCoprime f W)
    (hfu : ¬ IsUnit f) : False := by
  rcases hτ with rfl | rfl
  · simp only [one_mul] at he
    have hder : X + Y - W = X + 3 * Y := by omega
    exact hfila1 hder (hqdiv hder) (hqimp hder) hqcop hqu
  · simp only [neg_one_mul] at he
    have hW : W = -2 * X := by omega
    exact hfila2 hW (hfdiv hW) (hfcop hW) hfu

/--
Motor 1 (Dicotomía lineal exacta y paridad forzada):
Bajo `τ ∈ {1, -1}`, la ecuación de ejes mixtos `X + Y + W = τ * (X - Y)` equivale
exactamente a la disyunción de las dos ramas lineales, implica `2 ∣ W` y anula el
producto `(W + 2*X) * (W + 2*Y)`.
-/
theorem dicotomia_ejes_mixtos_exacta (X Y W τ : ℤ) (hτ : τ = 1 ∨ τ = -1) :
    (X + Y + W = τ * (X - Y) ↔
      (τ = 1 ∧ W = -2 * Y ∧ X + Y - W = X + 3 * Y) ∨
      (τ = -1 ∧ W = -2 * X ∧ X + Y - W = 3 * X + Y)) ∧
    (X + Y + W = τ * (X - Y) →
      (2 : ℤ) ∣ W ∧ (W + 2 * X) * (W + 2 * Y) = 0) := by
  constructor
  · constructor
    · intro he
      rcases hτ with rfl | rfl
      · left
        refine ⟨rfl, ?_, ?_⟩ <;> omega
      · right
        refine ⟨rfl, ?_, ?_⟩ <;> omega
    · rintro (⟨rfl, hW, _⟩ | ⟨rfl, hW, _⟩) <;> omega
  · intro he
    rcases hτ with rfl | rfl
    · have hW : W = -2 * Y := by omega
      constructor
      · exact ⟨-Y, by omega⟩
      · subst hW
        ring
    · have hW : W = -2 * X := by omega
      constructor
      · exact ⟨-X, by omega⟩
      · subst hW
        ring

/--
Motor 2a (Contradicción elemental de coprimalidad y divisibilidad):
Si `a ∣ b`, `IsCoprime a b` y `¬ IsUnit a`, se obtiene contradicción directa en `ℤ`.
-/
theorem coprime_dvd_not_unit {a b : ℤ}
    (hdvd : a ∣ b) (hcop : IsCoprime a b) (hnu : ¬ IsUnit a) : False :=
  hnu (hcop.isUnit_of_dvd' (dvd_refl a) hdvd)

/--
Motor 2b (Descarga de coprimalidad sobre el Teorema #6):
Elimina las hipótesis abstractas `hfila1` y `hfila2` de `ejes_mixtos_con_hipotesis_explicitas`
deduciendo ambas contradicciones directamente por `IsCoprime`.
-/
theorem descarga_coprimalidad_ejes_mixtos (X Y W τ q R f : ℤ)
    (hτ : τ = 1 ∨ τ = -1) (he : X + Y + W = τ * (X - Y))
    (hqdiv : X + Y - W = X + 3 * Y → q ∣ X + 3 * Y)
    (hqimp : X + Y - W = X + 3 * Y → q ∣ X + 3 * Y → q ∣ R)
    (hqcop : IsCoprime q R) (hqu : ¬ IsUnit q)
    (hfdiv : W = -2 * X → f ∣ W) (hfcop : W = -2 * X → IsCoprime f W)
    (hfu : ¬ IsUnit f) : False := by
  apply ejes_mixtos_con_hipotesis_explicitas X Y W τ q R f hτ he
    _ hqdiv hqimp hqcop hqu _ hfdiv hfcop hfu
  · intro _ hdiv himp hcop hnu
    exact coprime_dvd_not_unit (himp hdiv) hcop hnu
  · intro _ hdiv hcop hnu
    exact coprime_dvd_not_unit hdiv hcop hnu

/--
Motor 3 (Caracterización de no-unidades en ℤ y cota mínima `|a| ≥ 2`):
Un entero `a : ℤ` no es unidad si y solo si `a = 0 ∨ a ≤ -2 ∨ 2 ≤ a`. En particular,
todo factor entero `q ≥ 2` (por ejemplo, cualquier primo `p ≡ 1 (mod 4)`) satisface `¬ IsUnit q`.
-/
theorem no_unidad_en_Z_y_cota_2 (a : ℤ) :
    (IsUnit a ↔ a = 1 ∨ a = -1) ∧
    (¬ IsUnit a ↔ a = 0 ∨ a ≤ -2 ∨ 2 ≤ a) ∧
    (2 ≤ a → ¬ IsUnit a) := by
  have hu : IsUnit a ↔ a = 1 ∨ a = -1 := by
    constructor
    · rintro ⟨⟨x, y, hxy, _⟩, rfl⟩
      change x = 1 ∨ x = -1
      have habs : x.natAbs * y.natAbs = 1 := by
        rw [← Int.natAbs_mul, hxy]
        rfl
      have hx1 : x.natAbs = 1 := by
        cases hnx : x.natAbs with
        | zero => simp [hnx] at habs
        | succ m =>
          cases m with
          | zero => rfl
          | succ k =>
            cases hny : y.natAbs with
            | zero => simp [hny] at habs
            | succ l =>
              rw [hnx, hny, Nat.mul_succ] at habs
              omega
      omega
    · rintro (rfl | rfl)
      · exact isUnit_one
      · exact ⟨⟨-1, -1, by rfl, by rfl⟩, rfl⟩
  refine ⟨hu, ?_, ?_⟩
  · rw [hu]
    omega
  · intro h2 hunit
    rw [hu] at hunit
    omega

/--
Motor 4 (Necesidad estricta de las hipótesis del Teorema #6):
Testigos aritméticos exactos que prueban que omitir `τ ∈ {1, -1}`, `¬ IsUnit q`
o `IsCoprime f W` invalida el cierre por contradicción.
-/
theorem necesidad_hipotesis_ejes_mixtos_6 :
    -- 1. Sin τ ∈ {1, -1}: (X, Y, W, τ) = (1, 2, -3, 0) satisface la ecuación sin entrar en ninguna rama
    ((1 : ℤ) + 2 + (-3) = 0 * (1 - 2) ∧ (-3 : ℤ) ≠ -2 * 2 ∧ (-3 : ℤ) ≠ -2 * 1) ∧
    -- 2. Sin ¬ IsUnit q: (X, Y, W, τ, q, R) = (2, 3, -6, 1, 1, 5) satisface la rama τ = 1 con q unidad
    ((2 : ℤ) + 3 + (-6) = 1 * (2 - 3) ∧
      (2 : ℤ) + 3 - (-6) = 2 + 3 * 3 ∧
      (1 : ℤ) ∣ (2 + 3 * 3) ∧ (1 : ℤ) ∣ 5 ∧
      IsCoprime (1 : ℤ) 5 ∧ IsUnit (1 : ℤ)) ∧
    -- 3. Sin IsCoprime f W: (X, Y, W, τ, f) = (5, 1, -10, -1, 5) satisface la rama τ = -1 con f no unidad
    ((5 : ℤ) + 1 + (-10) = (-1) * (5 - 1) ∧
      (-10 : ℤ) = -2 * 5 ∧
      (5 : ℤ) ∣ (-10 : ℤ) ∧ ¬ IsUnit (5 : ℤ) ∧ ¬ IsCoprime (5 : ℤ) (-10)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by omega, by omega, by omega⟩
  · refine ⟨by omega, by omega, ⟨11, by omega⟩, ⟨5, by omega⟩, ?_, isUnit_one⟩
    exact ⟨1, 0, by ring⟩
  · refine ⟨by omega, by omega, ⟨-2, by omega⟩, ?_, ?_⟩
    · exact (no_unidad_en_Z_y_cota_2 5).2.2 (by omega)
    · intro hcop
      exact (no_unidad_en_Z_y_cota_2 5).2.2 (by omega)
        (hcop.isUnit_of_dvd' (dvd_refl 5) ⟨-2, by omega⟩)

/--
Teorema Maestro integrado del Teorema #6:
Reúne el extracto puro, la dicotomía lineal exacta con paridad de `W`, la descarga
de coprimalidad, la caracterización de no-unidades en `ℤ` y los tres testigos de necesidad.
-/
theorem teorema_6_maestro :
    (∀ X Y W τ : ℤ, τ = 1 ∨ τ = -1 →
      X + Y + W = τ * (X - Y) →
      ((τ = 1 ∧ W = -2 * Y ∧ X + Y - W = X + 3 * Y) ∨
       (τ = -1 ∧ W = -2 * X ∧ X + Y - W = 3 * X + Y)) ∧
      (2 : ℤ) ∣ W ∧ (W + 2 * X) * (W + 2 * Y) = 0) ∧
    (∀ X Y W τ q R f : ℤ,
      (τ = 1 ∨ τ = -1) → X + Y + W = τ * (X - Y) →
      (X + Y - W = X + 3 * Y → q ∣ X + 3 * Y) →
      (X + Y - W = X + 3 * Y → q ∣ X + 3 * Y → q ∣ R) →
      IsCoprime q R → ¬ IsUnit q →
      (W = -2 * X → f ∣ W) → (W = -2 * X → IsCoprime f W) →
      ¬ IsUnit f → False) ∧
    (∀ a : ℤ, ¬ IsUnit a ↔ a = 0 ∨ a ≤ -2 ∨ 2 ≤ a) ∧
    (((1 : ℤ) + 2 + (-3) = 0 * (1 - 2) ∧ (-3 : ℤ) ≠ -2 * 2 ∧ (-3 : ℤ) ≠ -2 * 1) ∧
     (IsCoprime (1 : ℤ) 5 ∧ IsUnit (1 : ℤ)) ∧
     ((5 : ℤ) ∣ (-10 : ℤ) ∧ ¬ IsUnit (5 : ℤ) ∧ ¬ IsCoprime (5 : ℤ) (-10))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y W τ hτ he
    have h := dicotomia_ejes_mixtos_exacta X Y W τ hτ
    exact ⟨h.1.mp he, h.2 he⟩
  · intro X Y W τ q R f hτ he hqdiv hqimp hqcop hqu hfdiv hfcop hfu
    exact descarga_coprimalidad_ejes_mixtos X Y W τ q R f hτ he hqdiv hqimp hqcop hqu hfdiv hfcop hfu
  · intro a
    exact (no_unidad_en_Z_y_cota_2 a).2.1
  · have hn := necesidad_hipotesis_ejes_mixtos_6
    exact ⟨hn.1, ⟨hn.2.1.2.2.2.2.1, hn.2.1.2.2.2.2.2⟩,
      ⟨hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2⟩⟩

#print axioms ejes_mixtos_con_hipotesis_explicitas
#print axioms dicotomia_ejes_mixtos_exacta
#print axioms coprime_dvd_not_unit
#print axioms descarga_coprimalidad_ejes_mixtos
#print axioms no_unidad_en_Z_y_cota_2
#print axioms necesidad_hipotesis_ejes_mixtos_6
#print axioms teorema_6_maestro

end CuadradosMagicos3x3.Teorema6
