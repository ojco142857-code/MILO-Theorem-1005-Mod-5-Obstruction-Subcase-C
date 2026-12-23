import Mathlib.Data.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Teorema1005ObstruccionMod5SubcasoC

namespace MILO.Teorema1005Verificado

/-- Motor 1: Salto 5-ádico automático a 25 y prohibición de valoración 5-ádica 1:
    si 5 ∣ g² − 8 K_A², entonces 25 ∣ g² − 8 K_A² y existe reducción exacta (g₁, K₁). -/
theorem salto_25_subcaso_C_1005 (g K_A : ℤ)
    (hdiv : (5 : ℤ) ∣ g ^ 2 - 8 * K_A ^ 2) :
    (25 : ℤ) ∣ g ^ 2 - 8 * K_A ^ 2 ∧
    ∃ g1 K1 : ℤ, g = 5 * g1 ∧ K_A = 5 * K1 ∧ g ^ 2 - 8 * K_A ^ 2 = 25 * (g1 ^ 2 - 8 * K1 ^ 2) := by
  obtain ⟨⟨g1, hg1⟩, ⟨K1, hK1⟩⟩ :=
    CuadradosMagicos3x3.Nivel3.Seccion8_56.obstruccion_mod5_subcaso_C g K_A hdiv
  have hid : g ^ 2 - 8 * K_A ^ 2 = 25 * (g1 ^ 2 - 8 * K1 ^ 2) := by
    rw [hg1, hK1]; ring
  exact ⟨⟨g1 ^ 2 - 8 * K1 ^ 2, hid⟩, g1, K1, hg1, hK1, hid⟩

/-- Motor 2: Exclusión incondicional de 5 para parejas coprimas (g, K_A). -/
theorem exclusion_coprimos_mod5_1005 (g K_A : ℤ)
    (hcop : IsCoprime g K_A) :
    ¬ ((5 : ℤ) ∣ g ^ 2 - 8 * K_A ^ 2) := by
  intro hdiv
  obtain ⟨hg5, hK5⟩ :=
    CuadradosMagicos3x3.Nivel3.Seccion8_56.obstruccion_mod5_subcaso_C g K_A hdiv
  obtain ⟨u, v, huv⟩ := hcop
  have h51 : (5 : ℤ) ∣ 1 := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hg5 u) (dvd_mul_of_dvd_right hK5 v)
  omega

/-- Motor 3: Puente a la rama par de la Sección 8.56:
    con K_A = 2 w v, g = 9 w² + v² y M = (v² − 7 w²)² + 32 w⁴ = g² − 8 K_A²,
    si IsCoprime w v entonces 5 ∤ M. -/
theorem puente_rama_par_subcaso_C_1005 (w v : ℤ) (hcop : IsCoprime w v) :
    ¬ ((5 : ℤ) ∣ (v ^ 2 - 7 * w ^ 2) ^ 2 + 32 * w ^ 4) := by
  intro hdiv
  have hid : (9 * w ^ 2 + v ^ 2) ^ 2 - 8 * (2 * w * v) ^ 2 =
      (v ^ 2 - 7 * w ^ 2) ^ 2 + 32 * w ^ 4 := by ring
  rw [← hid] at hdiv
  obtain ⟨hg5, hK5⟩ :=
    CuadradosMagicos3x3.Nivel3.Seccion8_56.obstruccion_mod5_subcaso_C (9 * w ^ 2 + v ^ 2) (2 * w * v) hdiv
  have hboth : (5 : ℤ) ∣ w ∧ (5 : ℤ) ∣ v := by
    have h1 : ((9 * w ^ 2 + v ^ 2 : ℤ) : ZMod 5) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hg5
    have h2 : ((2 * w * v : ℤ) : ZMod 5) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hK5
    push_cast at h1 h2
    have hzw : (w : ZMod 5) = 0 ∧ (v : ZMod 5) = 0 := by
      generalize (w : ZMod 5) = a at h1 h2
      generalize (v : ZMod 5) = b at h1 h2
      revert a b h1 h2
      decide
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd w 5).mp hzw.1,
           (ZMod.intCast_zmod_eq_zero_iff_dvd v 5).mp hzw.2⟩
  obtain ⟨a, b, hab⟩ := hcop
  have h51 : (5 : ℤ) ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right hboth.1 a) (dvd_mul_of_dvd_right hboth.2 b)
  omega

/-- Motor 4: No cuadraticidad de 8 ≡ 3 (mod 5) y descenso infinito 5-ádico para g² = 8 K_A². -/
theorem descenso_nulo_y_residuo_mod5_1005 :
    (∀ z : ZMod 5, z ^ 2 ≠ 3 ∧ z ^ 2 ≠ 2) ∧
    (∀ g K_A : ℤ, g ^ 2 - 8 * K_A ^ 2 = 0 → g = 0 ∧ K_A = 0) := by
  refine ⟨by decide, ?_⟩
  intro g K_A h0
  suffices h : ∀ n : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs ≤ n → a ^ 2 - 8 * b ^ 2 = 0 → a = 0 ∧ b = 0 by
    exact h (g.natAbs + K_A.natAbs) g K_A le_rfl h0
  intro n
  induction n with
  | zero =>
    intro a b hle _
    omega
  | succ k ih =>
    intro a b hle heq
    have hdiv : (5 : ℤ) ∣ a ^ 2 - 8 * b ^ 2 := by rw [heq]; exact dvd_zero 5
    obtain ⟨_, a1, b1, ha1, hb1, h25⟩ := salto_25_subcaso_C_1005 a b hdiv
    have heq1 : a1 ^ 2 - 8 * b1 ^ 2 = 0 := by omega
    by_cases hzero : a = 0 ∧ b = 0
    · exact hzero
    · have hlt : a1.natAbs + b1.natAbs ≤ k := by
        have ha : a.natAbs = 5 * a1.natAbs := by rw [ha1, Int.natAbs_mul]; norm_num
        have hb : b.natAbs = 5 * b1.natAbs := by rw [hb1, Int.natAbs_mul]; norm_num
        have hpos : 0 < a.natAbs + b.natAbs := by omega
        omega
      obtain ⟨rfl, rfl⟩ := ih a1 b1 hlt heq1
      omega

/-- Motor 5: Contraste con primos p ≡ ±1 (mod 8) (p = 7, 17, 23) y necesidad del coeficiente 8. -/
theorem contraste_primos_y_necesidad_1005 :
    ((7 : ℤ) ∣ (1 : ℤ) ^ 2 - 8 * 1 ^ 2 ∧ ¬ ((7 : ℤ) ∣ 1)) ∧
    ((17 : ℤ) ∣ (5 : ℤ) ^ 2 - 8 * 1 ^ 2 ∧ ¬ ((17 : ℤ) ∣ 5) ∧ ¬ ((17 : ℤ) ∣ 1)) ∧
    ((23 : ℤ) ∣ (3 : ℤ) ^ 2 - 8 * 2 ^ 2 ∧ ¬ ((23 : ℤ) ∣ 3) ∧ ¬ ((23 : ℤ) ∣ 2)) ∧
    ((5 : ℤ) ∣ (3 : ℤ) ^ 2 - 9 * 1 ^ 2 ∧ ¬ ((5 : ℤ) ∣ 3) ∧ ¬ ((5 : ℤ) ∣ 1)) := by
  decide

/-- Teorema Maestro del paquete #1005: unifica el Teorema #1005 oficial (`obstruccion_mod5_subcaso_C`)
    con el salto a 25, la exclusión para coprimos, el puente a la rama par de 8.56 y el descenso nulo. -/
theorem teorema_1005_maestro :
    (∀ g K_A : ℤ, (5 : ℤ) ∣ g ^ 2 - 8 * K_A ^ 2 →
      (5 : ℤ) ∣ g ∧ (5 : ℤ) ∣ K_A ∧ (25 : ℤ) ∣ g ^ 2 - 8 * K_A ^ 2) ∧
    (∀ g K_A : ℤ, IsCoprime g K_A → ¬ ((5 : ℤ) ∣ g ^ 2 - 8 * K_A ^ 2)) ∧
    (∀ w v : ℤ, IsCoprime w v → ¬ ((5 : ℤ) ∣ (v ^ 2 - 7 * w ^ 2) ^ 2 + 32 * w ^ 4)) ∧
    (∀ g K_A : ℤ, g ^ 2 - 8 * K_A ^ 2 = 0 → g = 0 ∧ K_A = 0) := by
  refine ⟨?_, exclusion_coprimos_mod5_1005, puente_rama_par_subcaso_C_1005, descenso_nulo_y_residuo_mod5_1005.2⟩
  intro g K_A hdiv
  obtain ⟨hg5, hK5⟩ := CuadradosMagicos3x3.Nivel3.Seccion8_56.obstruccion_mod5_subcaso_C g K_A hdiv
  exact ⟨hg5, hK5, (salto_25_subcaso_C_1005 g K_A hdiv).1⟩

#print axioms CuadradosMagicos3x3.Nivel3.Seccion8_56.obstruccion_mod5_subcaso_C
#print axioms salto_25_subcaso_C_1005
#print axioms exclusion_coprimos_mod5_1005
#print axioms puente_rama_par_subcaso_C_1005
#print axioms descenso_nulo_y_residuo_mod5_1005
#print axioms contraste_primos_y_necesidad_1005
#print axioms teorema_1005_maestro

end MILO.Teorema1005Verificado
