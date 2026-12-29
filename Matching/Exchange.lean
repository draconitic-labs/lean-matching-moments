module

public import Matching.Cofactor
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Interval.Finset.Fin

/-!
# A row-by-row bound on a minimum-cost assignment

The rows are iterates of one common linear map. The starting vectors
are arbitrary. Only cheaper assignments obtained by changing one or
two rows are needed. Work over an integral domain, so the argument
also applies to polynomial coefficients.
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Exchange
open Finset Matrix
open Front Layers

variable {R : Type*} [CommRing R] {n : ℕ}
local notation "V" => Fin n → R
local notation "Sq" => Matrix (Fin n) (Fin n) R

/-- The coefficient of row j in v, scaled by the determinant. -/
def coeff (M : Sq) (j : Fin n) (v : V) := Mᵀ.cramer v j

theorem coeff_eq (M : Sq) (j : Fin n) (v : V) :
    coeff M j v = (M.updateRow j v).det :=
  cramer_transpose_apply M v j

theorem rebuild (M : Sq) (v : V) :
    ∑ j, coeff M j v • M j = M.det • v := by
  have e := mulVec_cramer Mᵀ v
  rw [det_transpose] at e
  funext l
  rw [←e,Finset.sum_apply,mulVec,dotProduct]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem transport (M : Sq) (i : Fin n) (v : V) (D : (V) →ₗ[R] (V)) :
    ∑ j, coeff M j v * coeff M i (D (M j)) = M.det * coeff M i (D v) := by
  have e := congrArg (fun w => coeff M i (D w)) (rebuild M v)
  simpa only [coeff,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e

/-- The two-row exchange identity in the case where both changed
matrices are singular. -/
theorem swap_zero (M : Sq) {i j : Fin n} (v w : V)
    (one : (M.updateRow i v).det = 0)
    (two : ((M.updateRow i v).updateRow j w).det = 0) :
    coeff M j v * coeff M i w = 0 := by
  have e := congrArg (fun u => coeff M j u) (rebuild (M.updateRow i v) w)
  simp only [coeff,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,one,zero_mul] at e
  rw [sum_eq_single i] at e
  · rw [updateRow_self,cramer_transpose_apply,updateRow_idem] at e
    rwa [mul_comm,coeff,coeff,cramer_transpose_apply]
  · intro l _ nd
    rcases eq_or_ne j l with rfl|neq
    · rw [cramer_transpose_apply,two,zero_mul]
    rw [updateRow_ne nd,cramer_transpose_row_self,Pi.single_eq_of_ne neq,mul_zero]
  · simp

/-- The iterates for row i are numbered starting with zero. -/
structure Orbit (R : Type*) [CommRing R] (n : ℕ) where
  row : Fin n → ℕ → Fin n → R
  move : ℕ → (Fin n → R) →ₗ[R] (Fin n → R)
  add : ∀ i k r, move r (row i k) = row i (k+r)

namespace Orbit

variable (A : Orbit R n) (k : Fin n → ℕ)

def mat : Sq := Matrix.of fun i => A.row i (k i)

theorem update (i : Fin n) (t : ℕ) :
    A.mat (Function.update k i t) = (A.mat k).updateRow i (A.row i t) := by
  ext j l
  by_cases h : j = i <;> simp [mat, Matrix.updateRow_apply,h]

def Best : Prop :=
  (A.mat k).det ≠ 0 ∧ ∀ u, cost u < cost k → (A.mat u).det = 0

theorem price (i : Fin n) (v : ℕ) :
    cost (Function.update k i v) + (i.val+1)*k i = cost k + (i.val+1)*v := by
  have tag (u : Fin n → ℕ) : cost u = ∑ j, (j.val+1)*u j := by
    simp [cost,weight,total,add_mul,sum_add_distrib]
  rw [tag,tag,←add_sum_erase _ _ (mem_univ i),←add_sum_erase _ (fun j => (j.val+1)*k j)
    (mem_univ i),Function.update_self]
  have e : ∑ j ∈ univ.erase i, (j.val+1)*(Function.update k i v j) =
      ∑ j ∈ univ.erase i, (j.val+1)*k j :=
    sum_congr rfl fun j m => by rw [Function.update_of_ne (mem_erase.mp m).1]
  rw [e]
  omega

variable {A k}

theorem single (b : A.Best k) (i : Fin n) {s : ℕ} (pos : 0 < s) (l : s ≤ k i) :
    ((A.mat k).updateRow i (A.row i (k i - s))).det = 0 := by
  rw [←update]
  apply b.2
  have eq := price k i (k i-s)
  have d : (i.val+1)*(k i-s) < (i.val+1)*k i := Nat.mul_lt_mul_of_pos_left (show k i - s < k i by omega) (Nat.succ_pos i.val)
  omega

theorem double (b : A.Best k) {j i : Fin n} (lt : j < i)
    {r s : ℕ} (pos : 0 < s) (le : r ≤ s) (l : s ≤ k i) :
    (((A.mat k).updateRow i (A.row i (k i - s))).updateRow j (A.row j (k j + r))).det = 0 := by
  rw [←update,←update]
  apply b.2
  have p := price k i (k i-s)
  have q := price (Function.update k i (k i-s)) j (k j+r)
  rw [Function.update_of_ne lt.ne, Nat.mul_add] at q
  have d : (j.val+1)*r < (i.val+1)*s := (Nat.mul_le_mul_left (j.val+1) le).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ lt) pos)
  have t : (i.val+1)*(k i-s) + (i.val+1)*s = (i.val+1)*k i := by
    rw [←Nat.mul_add,Nat.sub_add_cancel l]
  omega

variable (A k)

def out (i : Fin n) (s : Fin (k i)) (j : Fin n) :=
  coeff (A.mat k) j (A.row i (k i - (s.val+1)))

def back (i : Fin n) (j : Fin n) (r : Fin (k i)) :=
  coeff (A.mat k) i (A.row j (k j + (r.val+1)))

def left (i : Fin n) : Matrix (Fin (k i)) (↥(Ioi i)) R :=
  Matrix.of fun s j => A.out k i s j

def right (i : Fin n) : Matrix (↥(Ioi i)) (Fin (k i)) R :=
  Matrix.of fun j r => A.back k i j r

variable {A k}

theorem triangle (b : A.Best k) (i : Fin n) (s r : Fin (k i)) (le : r ≤ s) :
    (A.left k i * A.right k i) s r =
    if r = s then (A.mat k).det * (A.mat k).det else 0 := by
  have l : s.val+1 ≤ k i := s.isLt
  have u : r.val+1 ≤ s.val+1 := Nat.succ_le_succ le
  have e : (A.left k i * A.right k i) s r =
      ∑ j, A.out k i s j * A.back k i j r := by
    rw [Matrix.mul_apply]
    change (∑ j : ↥(Ioi i), A.out k i s j.val * A.back k i j.val r) = _
    refine (Finset.sum_attach (Ioi i) (fun j => A.out k i s j * A.back k i j r)).trans ?_
    refine sum_subset (subset_univ _) ?_
    intro j _ m
    have a : j ≤ i := le_of_not_gt (fun h => m (mem_Ioi.mpr h))
    rcases a.eq_or_lt with rfl|lt
    · rw [out,coeff_eq,single b j (Nat.succ_pos _) l,zero_mul]
    exact swap_zero _ _ _ (single b i (Nat.succ_pos _) l)
      (double b lt (Nat.succ_pos _) u l)
  rw [e]
  have w := transport (A.mat k) i (A.row i (k i - (s.val+1))) (A.move (r.val+1))
  have row (j : Fin n) : A.mat k j = A.row j (k j) := rfl
  simp only [row,A.add] at w
  unfold out back
  rw [w]
  split
  next h =>
    subst r
    rw [Nat.sub_add_cancel l, coeff_eq]
    change _ * ((A.mat k).updateRow i (A.mat k i)).det = _
    rw [updateRow_eq_self]
  next ne =>
    have h : r.val < s.val := lt_of_le_of_ne le (fun e => ne (Fin.ext e))
    rw [coeff_eq,show k i - (s.val+1) + (r.val+1) = k i - (s.val-r.val) by omega]
    change _ * ((A.mat k).updateRow i _).det = _
    rw [single b i (by omega) (by omega),mul_zero]

theorem bound [IsDomain R] (b : A.Best k) (i : Fin n) : k i ≤ n-1-i.val := by
  have tri : (A.left k i * A.right k i).IsUpperTriangular := by
    intro s r lt
    exact (triangle b i s r (le_of_lt lt)).trans (ite_eq_right (ne_of_lt lt))
  have d : (A.left k i * A.right k i).det ≠ 0 := by
    rw [det_of_isUpperTriangular tri]
    apply prod_ne_zero_iff.mpr
    intro s _
    rw [triangle b i s s le_rfl,ite_eq_left rfl]
    exact mul_ne_zero b.1 b.1
  have q := (rank_mul_le_left (A.left k i) (A.right k i)).trans (rank_le_card_width _)
  rw [rank_of_det_ne_zero d,Fintype.card_fin,Fintype.card_coe,Fin.card_Ioi] at q
  exact q

theorem budget [IsDomain R] (b : A.Best k) : total k ≤ n.choose 2 := by
  calc
    _ ≤ ∑ i : Fin n, i.rev.val :=
      sum_le_sum fun i _ => by rw [Fin.val_rev]; have h := bound b i; omega
    _ = ∑ i : Fin n, i.val := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) Fin.val
    _ = _ := by rw [staircase_sum,Nat.choose_two_right]

end Orbit

end BipartiteRank.Exchange
