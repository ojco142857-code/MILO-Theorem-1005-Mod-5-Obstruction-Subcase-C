import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace CuadradosMagicos3x3.Nivel3.Seccion8_56

private lemma sq_mod_5 (x : ℤ) :
    x ^ 2 % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
  have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  have hsq : x ^ 2 % 5 = (x % 5) ^ 2 % 5 := by rw [sq, sq, Int.mul_emod]
  rcases h with h | h | h | h | h <;> rw [hsq, h] <;> norm_num

private lemma dvd_5_of_sq_mod_5 (x : ℤ) (hx : x ^ 2 % 5 = 0) : (5 : ℤ) ∣ x := by
  have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  have hsq : x ^ 2 % 5 = (x % 5) ^ 2 % 5 := by rw [sq, sq, Int.mul_emod]
  rcases h with h | h | h | h | h
  · exact Int.dvd_of_emod_eq_zero h
  · rw [hsq, h] at hx; norm_num at hx
  · rw [hsq, h] at hx; norm_num at hx
  · rw [hsq, h] at hx; norm_num at hx
  · rw [hsq, h] at hx; norm_num at hx

/-- Teorema #1005 del Índice Maestro de MILO (`obstruccion_mod5_subcaso_C`,
    Sección 8.56, `FORMAL_N3/FiltroCuarticoSubcasoC_8_56.lean`, líneas 89–103). -/
theorem obstruccion_mod5_subcaso_C
    (g K_A : ℤ)
    (hdiv : (5 : ℤ) ∣ g ^ 2 - 8 * K_A ^ 2) :
    (5 : ℤ) ∣ g ∧ (5 : ℤ) ∣ K_A := by
  have h0 : (g ^ 2 - 8 * K_A ^ 2) % 5 = 0 := Int.emod_eq_zero_of_dvd hdiv
  have hsub : (g ^ 2 - 8 * K_A ^ 2) % 5 = (g ^ 2 % 5 - (8 * K_A ^ 2) % 5) % 5 :=
    Int.sub_emod _ _ _
  have hmul : (8 * K_A ^ 2) % 5 = (8 * (K_A ^ 2 % 5)) % 5 := by
    rw [Int.mul_emod, Int.mul_emod 8 (K_A ^ 2 % 5), Int.emod_emod]
  rw [hsub, hmul] at h0
  have hg := sq_mod_5 g
  have hk := sq_mod_5 K_A
  have hg0 : g ^ 2 % 5 = 0 := by omega
  have hk0 : K_A ^ 2 % 5 = 0 := by omega
  exact ⟨dvd_5_of_sq_mod_5 g hg0, dvd_5_of_sq_mod_5 K_A hk0⟩

#print axioms obstruccion_mod5_subcaso_C

end CuadradosMagicos3x3.Nivel3.Seccion8_56
