module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# A determinant bound from the squared entry norms
-/

@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace BipartiteRank.Fourier

variable {n : ℕ}

lemma amgm (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (t : ℝ) (ht : ∑ i, a i ≤ (n:ℝ)*t) : ∏ i, a i ≤ t^n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean univ (fun _ => (1:ℝ)) a
    (by simp) (by simpa using hp) (fun i _ => ha i)
  simp only [Real.rpow_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] at h
  have hprod : 0 ≤ ∏ i, a i := prod_nonneg fun i _ => ha i
  have u := h.trans ((div_le_iff₀ hp).mpr (by rwa [mul_comm t]))
  have e := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) u n
  rwa [Real.rpow_inv_natCast_pow hprod hn.ne'] at e

theorem det_bound (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (ht : ∑ j, ∑ i, ‖M i j‖^2 ≤ (n:ℝ)*t) : ‖M.det‖^2 ≤ t^n := by
  let G := Mᴴ * M
  have hG : PosSemidef G := posSemidef_conjTranspose_mul_self _
  let a := hG.1.eigenvalues
  have ha : ∀ i, 0 ≤ a i := hG.eigenvalues_nonneg
  have hsum : ∑ i, a i ≤ (n:ℝ)*t := by
    have z : G.trace = ↑(∑ i, a i) := by
      rw [Complex.ofReal_sum,hG.1.trace_eq_sum_eigenvalues]
      rfl
    apply le_trans _ ht
    have hnz : ‖G.trace‖ = ∑ i, a i := by
      rw [z,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun i _ => ha i)]
    rw [←hnz, Matrix.trace]
    refine (norm_sum_le _ _).trans <| sum_le_sum fun i _ => ?_
    change ‖(Mᴴ*M) i i‖ ≤ _
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans <| sum_le_sum fun j _ => ?_
    simp [Matrix.conjTranspose_apply,sq]
  have e : ‖G.det‖ = ∏ i, a i := by
    rw [hG.1.det_eq_prod_eigenvalues,norm_prod]
    apply prod_congr rfl
    intro i _
    change ‖(↑(a i) : ℂ)‖ = a i
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha i)]
  calc
    _ = ‖G.det‖ := by simp [G,det_mul,det_conjTranspose,sq]
    _ = ∏ i, a i := e
    _ ≤ _ := amgm hn a ha t hsum

end BipartiteRank.Fourier
