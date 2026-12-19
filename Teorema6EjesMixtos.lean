import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Coprime.Basic
import Lean.Elab.Tactic.Omega

namespace CuadradosMagicos3x3

/--
Teorema #6 del Índice Maestro de MILO (`ejes_mixtos_con_hipotesis_explicitas`).
Extracto puro verificado de `FORMAL/AuditoriaPrecisionesNivel2.lean` (líneas 31--47).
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

#print axioms ejes_mixtos_con_hipotesis_explicitas

end CuadradosMagicos3x3
