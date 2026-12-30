module

public import Matching.Capacity
public import Matching.Projection
import Mathlib.Tactic

/-!
# Reading a determinant coefficient from a smaller bordered matrix

Triangularization uses only multiplication over formal power series.
-/

@[expose] public section
noncomputable section

open Finset PowerSeries Matrix
namespace BipartiteRank.Border

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {R : Type*} [CommRing R]

theorem blocks (T F : Matrix I I R) (U : Matrix I J R) (V B : Matrix J I R)
    (D : Matrix J J R) (a : R) (h : a • T + U * B = F) (w : D * B = a • V) :
    (fromBlocks T U (-V) D).det * a ^ Fintype.card I = F.det * D.det := by
  let H : Matrix I I R := a • 1
  have g : fromBlocks T U (-V) D * fromBlocks H 0 B 1 = fromBlocks F U 0 D := by
    rw [fromBlocks_multiply]
    simp only [H,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_zero,zero_add,
      h,w,smul_neg,neg_add_cancel]
  have e := congrArg Matrix.det g
  rw [det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁] at e
  simpa only [H,det_smul,det_one,mul_one] using e

abbrev S := PowerSeries ℚ

def shift (f : S) (q : ℕ) : S := mk fun k ↦ coeff (k+q) f

theorem cut (f : S) (q : ℕ) :
    X^q * shift f q + (∑ t : Fin q, C (coeff t.val f) * X^t.val) = f := by
  ext k
  rw [map_add, map_sum,coeff_X_pow_mul']
  simp_rw [coeff_C_mul,coeff_X_pow]
  by_cases h : k < q
  · rw [ite_eq_right (not_le.mpr h),zero_add,
      sum_eq_single_of_mem (⟨k,h⟩ : Fin q) (mem_univ _)]
    · simp
    intro i _ hi
    rw [ite_eq_right (show k ≠ i.val from fun e ↦ hi (Fin.ext e.symm)),mul_zero]
  rw [ite_eq_left (le_of_not_gt h),shift,coeff_mk,Nat.sub_add_cancel (le_of_not_gt h)]
  refine (add_eq_left.mpr (sum_eq_zero (fun i _ ↦ ?_)))
  rw [ite_eq_right (show k ≠ i.val by omega),mul_zero]

def diag (w : J → ℕ) (c : J → ℚ) : Matrix J J S :=
  diagonal fun j ↦ C (c j) * X ^ w j

theorem diag_det (w : J → ℕ) (c : J → ℚ) :
    (diag w c).det = C (∏ j, c j) * X ^ (∑ j, w j) := by
  rw [diag,det_diagonal,prod_mul_distrib,map_prod,prod_pow_eq_pow_sum]

theorem witness (F T : Matrix I I S) (U : Matrix I J S)
    (V B : Matrix J I S) (w : J → ℕ) (c : J → ℚ) (a : ℚ) (q L : ℕ)
    (h : (X:S) ^ q • T + U * B = C a • F)
    (z : diag w c * B = (X:S) ^ q • V) (p : ∀ j, 0 < w j)
    (balance : q * Fintype.card I = L + ∑ j, w j)
    (test : (fromBlocks (T.map constantCoeff) (U.map constantCoeff)
       (-(V.map constantCoeff)) (0 : Matrix J J ℚ)).det ≠ 0) :
    coeff L F.det ≠ 0 := by
  have v := blocks T (C a • F) U V B (diag w c) (X ^ q) h z
  have b := congrArg (coeff (q * Fintype.card I)) v
  rw [← pow_mul,det_smul,diag_det,← mul_assoc] at b
  rw [coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,balance,coeff_mul_X_pow,coeff_zero_eq_constantCoeff_apply,
    mul_comm _ (C _),coeff_C_mul,← map_pow,coeff_C_mul] at b
  intro hz
  rw [hz,mul_zero,mul_zero] at b
  have hd : (diag w c).map constantCoeff = 0 := by
    ext i j
    by_cases e : i = j
    · subst j
      simp [diag,zero_pow (p i).ne']
    simp [diag,e]
  rw [RingHom.map_det] at b
  change ((fromBlocks T U (-V) (diag w c)).map constantCoeff).det = 0 at b
  have hn : (-V).map constantCoeff = -(V.map constantCoeff) := by ext; simp
  rw [fromBlocks_map,hd,hn] at b
  exact test b

end BipartiteRank.Border
