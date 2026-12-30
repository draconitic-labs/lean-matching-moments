module

public import Matching.Energy
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# Augmenting the Gram matrix by one row

For a square matrix M add the squared length of wM to the
Frobenius energy. If w has unit entries the corresponding Gram
determinant is multiplied by n+1.
-/

@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace BipartiteRank.Fourier
variable {n : ℕ}

def extra (M : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) : ℝ :=
  ∑ i, ((∑ j, ‖M j i‖^2) + ‖∑ j, w j * M j i‖^2)

theorem extra_det (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℂ) (hu : ∀ j, ‖w j‖ = 1)
    (s : ℝ) (hs : extra M w ≤ n*s) :
    ((n:ℝ)+1) * ‖M.det‖^2 ≤ s^n := by
  let W := replicateRow Unit w
  let G := Mᴴ*M + (W*M)ᴴ*(W*M)
  have hG : PosSemidef G := (posSemidef_conjTranspose_mul_self M).add
    (posSemidef_conjTranspose_mul_self (W*M))
  have hdet : (1 + Wᴴ * W).det = (n:ℂ)+1 := by
    rw [det_one_add_mul_comm,det_unique]
    simp [W,dotProduct,Complex.mul_conj',hu]
    ring
  have hd : ‖G.det‖ = ((n:ℝ)+1) * ‖M.det‖^2 := by
    have hg : G = Mᴴ * (1 + Wᴴ * W) * M := by
      simp [G,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
    rw [hg,det_mul,det_mul,hdet,det_conjTranspose,norm_mul,norm_mul,
      norm_star]
    have e : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [e]
    ring
  have tr : G.trace = ↑(extra M w) := by
    unfold extra
    rw [trace, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    have gg {ι : Type} [Fintype ι] (B : Matrix ι (Fin n) ℂ) :
        (Bᴴ*B) i i = ↑(∑ j, ‖B j i‖^2) := by
      simp [Matrix.mul_apply,Complex.conj_mul',Complex.ofReal_sum]
    unfold G
    rw [diag_apply,Matrix.add_apply,gg,gg]
    simp [W,Matrix.mul_apply]
  let a := hG.1.eigenvalues
  have ha : ∀ i, 0 ≤ a i := hG.eigenvalues_nonneg
  have hsum : ∑ i, a i = extra M w := by
    apply Complex.ofReal_injective
    rw [← tr, hG.1.trace_eq_sum_eigenvalues, Complex.ofReal_sum]
    rfl
  rw [← hd]
  calc
    ‖G.det‖ = ∏ i, a i := by
      rw [hG.1.det_eq_prod_eigenvalues,norm_prod]
      apply prod_congr rfl
      intro i _
      change ‖(↑(a i) : ℂ)‖ = a i
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha i)]
    _ ≤ s^n := amgm hn _ ha s (hsum.le.trans hs)

end BipartiteRank.Fourier
