module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
# The discrete Fourier matrix and its energy identity
-/

@[expose] public section
noncomputable section
open Matrix Finset
open scoped ComplexConjugate Matrix
namespace BipartiteRank.Fourier

variable {n : ℕ} {z : ℂ}

def frame (n : ℕ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  .of fun j i => z^(i.val*j.val)

def energy (v : Fin n → ℂ) := ∑ i, ‖v i‖^2

theorem geometric (h : z^n = 1) (hne : z ≠ 1) :
    ∑ j : Fin n, z^j.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  have he := geom_sum_mul z n
  rw [h, sub_self] at he
  exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne)

theorem gram (hz : IsPrimitiveRoot z n) :
    (frame n z)ᴴ * frame n z = (n:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i k
  have hn : n ≠ 0 := by have := i.isLt; omega
  have h (i : Fin n) : conj (z^i.val) * z^i.val = 1 := by
    rw [Complex.conj_mul',norm_pow,hz.norm'_eq_one hn];simp
  let r := conj (z^i.val) * z^k.val
  have he (j : Fin n) :
      ((frame n z)ᴴ i j)*(frame n z j k) = r^j.val := by
    simp [frame,r,mul_pow,pow_mul]
  rw [Matrix.mul_apply]
  simp only [he]
  by_cases eq : i = k
  · have hr : r = 1 := by simp only [r,← eq,h]
    simp [hr,eq]
  rw [show ((n:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i k = 0 by simp [eq]]
  apply geometric
  · dsimp [r]
    rw [mul_pow,←map_pow,←pow_mul,←pow_mul,mul_comm i.val n,mul_comm k.val n,
      pow_mul,pow_mul,hz.pow_eq_one]
    simp
  · intro h1
    have e : z^i.val = z^k.val :=
      mul_left_cancel₀ (left_ne_zero_of_mul (show conj (z^i.val) * z^i.val ≠ 0 by rw [h];simp))
        ((h i).trans h1.symm)
    exact eq (Fin.ext (hz.pow_inj i.isLt k.isLt e))

theorem dot (v : Fin n → ℂ) :
    star v ⬝ᵥ v = ↑(energy v) := by
  simp [dotProduct,energy,Complex.conj_mul']

theorem energy_frame (hz : IsPrimitiveRoot z n) (v : Fin n → ℂ) :
    energy (frame n z *ᵥ v) = (n:ℝ)*energy v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,←dot,←dot,star_mulVec,
    ←dotProduct_mulVec,mulVec_mulVec,gram hz,smul_mulVec,one_mulVec,dotProduct_smul]
  rfl

end BipartiteRank.Fourier
