module

public import Matching.Projection
public import Matching.Complete
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Ring

/-!
# A single integer determinant test

Rows (i,m) with m at least the label of i under the chosen permutation
are the required interpolation equations. The other rows are coordinate
vectors. They fix unused variables at zero, keeping a square index type.
-/

@[expose] public section
noncomputable section

namespace BipartiteRank.Projection
open Finset

variable {n D : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E] (π : Perm n)
variable {R S : Type*} [CommRing R] [CommRing S]

abbrev Idx (n D : ℕ) := Fin n × Fin (D+1)

def window (D : ℕ) (x y : R) : Matrix (Idx n D) (Idx n D) R :=
  Matrix.of fun r c ↦
    if (π r.1).val ≤ r.2.val then
      if E r.1 c.1 ∧ c.2.val ≤ r.2.val then
        (r.2.val.choose c.2.val : R) * (x^r.1.val * y^c.1.val)^(r.2.val-c.2.val)
      else 0
    else if π r.1 = c.1 ∧ D - r.2.val = c.2.val then 1 else 0

theorem transfer (f : R →+* S) (x y : R) :
    f (window E π D x y).det = (window E π D (f x) (f y)).det := by
  rw [RingHom.map_det]
  congr 1
  ext r c
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,window,Matrix.of_apply]
  split_ifs <;> simp

def input (w : Idx n D → ℚ) (j : Fin n) (l : ℕ) : ℚ :=
  if h : l < D+1 then w (j,⟨l,h⟩) / l.factorial else 0

theorem row_sum (z : ℚ) (m : Fin (D+1)) (w : Idx n D → ℚ) (j : Fin n) :
    (∑ l : Fin (D+1), (if l.val ≤ m.val then
        (m.val.choose l.val : ℚ) * z^(m.val-l.val) else 0) * w (j,l)) =
    (m.val.factorial : ℚ) * ∑ p ∈ antidiagonal m.val,
      (z^p.1 * algebraMap ℚ ℚ (1 / (p.1.factorial : ℚ))) * input w j p.2 := by
  simp_rw [ite_mul,zero_mul]
  rw [← sum_filter, mul_sum]
  have ht : ∀ p ∈ antidiagonal m.val, p.2 < D+1 := by
    intro p hp
    have e := mem_antidiagonal.mp hp
    omega
  refine sum_bij' (fun l _ ↦ (m.val-l.val,l.val)) (fun p hp ↦ ⟨p.2,ht p hp⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro l hl
    exact mem_antidiagonal.mpr (Nat.sub_add_cancel (mem_filter.mp hl).2)
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, by
      have eq := mem_antidiagonal.mp hp
      exact (Nat.le_add_left p.2 p.1).trans_eq eq⟩
  · intro l _
    rfl
  · rintro ⟨a,b⟩ hp
    have e : a+b=m.val := mem_antidiagonal.mp hp
    simp only [← e,Nat.add_sub_cancel]
  · intro l hl
    have le : l.val ≤ m.val := (mem_filter.mp hl).2
    simp only [Nat.cast_choose ℚ le, input, dite_eq_left l.isLt, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring

theorem action (x y : ℚ) (w : Idx n D → ℚ) (i : Fin n) (m : Fin (D+1))
    (hle : (π i).val ≤ m.val) :
    (window E π D x y).mulVec w (i,m) =
      (m.val.factorial : ℚ) * entry E x y (input w) i m.val := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,entry,mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : E i j
  · simp only [window,Matrix.of_apply,ite_eq_left hle,h,true_and]
    exact row_sum _ m w j
  · simp [window, hle, h]

theorem rank_of_window (x y : ℚ) (s : ∑ i, (π i).val = D)
    (h : (window E π D x y).det ≠ 0) : rank E ≤ (D : ℕ∞) := by
  have hs : Function.Surjective (window E π D x y).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  apply rank_of_interpolation E x y (fun i ↦ (π i).val) s
  intro j
  let b : Idx n D → ℚ := fun r ↦ (r.2.val.factorial : ℚ) *
    (if r.2.val = (π r.1).val then (1 : Matrix (Fin n) (Fin n) ℚ) r.1 j else 0)
  obtain ⟨w,hw⟩ := hs b
  refine ⟨input w, ?_⟩
  intro i m hl hm
  let k : Fin (D+1) := ⟨m,Nat.lt_succ_of_le hm⟩
  have z := congrFun hw (i,k)
  rw [action E π x y w i k hl] at z
  exact mul_left_cancel₀ (show (m.factorial : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr
    (Nat.factorial_pos m).ne') z

/-- A single evaluation over any commutative ring suffices. -/
theorem rank_of_mod (x y : ℤ)
    (h : (window E π D (x : R) (y : R)).det ≠ 0) (s : ∑ i, (π i).val = D) :
    rank E ≤ (D : ℕ∞) := by
  have hz : (window E π D x y).det ≠ 0 := by
    intro h0
    have f := transfer (D := D) E π (Int.castRingHom R) x y
    apply h
    simpa only [h0,map_zero,Int.coe_castRingHom] using f.symm
  apply rank_of_window E π (x : ℚ) (y : ℚ) s
  have f := transfer (D := D) E π (Int.castRingHom ℚ) x y
  simp only [Int.coe_castRingHom] at f
  rw [← f]
  exact Int.cast_ne_zero.mpr hz

theorem challenge (x y : ℤ)
    (h : (window E π (n * (n-1) / 2) (x : R) (y : R)).det ≠ 0) :
    rank E ≤ ((n * (n-1) / 2 : ℕ) : ℕ∞) := by
  apply rank_of_mod E π x y h
  exact (Equiv.sum_comp π (fun i ↦ i.val)).trans (staircase_sum n)

end BipartiteRank.Projection
