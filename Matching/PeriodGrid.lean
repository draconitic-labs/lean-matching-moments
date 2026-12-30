module

public import Matching.PeriodChoose
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# Changing a basis separately in each residue class
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Period

variable {R : Type*} [CommRing R]

open Matrix
variable {p n : ℕ}

def grid (n p : ℕ) (x : R) (d : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  .of fun i j => if j.val % p = i.val % p ∧ j.val / p ≤ i.val / p
    then gauss x (i.val / p) (j.val / p) * d (j.val / p) else 0

theorem grid_det (n p : ℕ) (x : R) (d : ℕ → R) :
    (grid n p x d).det = ∏ i : Fin n, d (i.val/p) := by
  have low : (grid n p x d).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    refine ite_eq_right ?_
    rintro ⟨eq,hi⟩
    have e := Nat.add_le_add_left (Nat.mul_le_mul_left p hi) (i.val % p)
    rw [Nat.mod_add_div,←eq,Nat.mod_add_div] at e
    exact hij.not_ge e
  rw [det_of_isLowerTriangular _ low]
  simp [grid]

theorem grid_sum (hp : 0 < p) (x : R) (d : ℕ → R) (i : Fin n) (f : ℕ → ℕ → R) :
    (∑ j : Fin n, grid n p x d i j * f (j.val%p) (j.val/p)) =
      ∑ h ∈ range (i.val/p+1), gauss x (i.val/p) h * d h * f (i.val%p) h := by
  simp only [grid,of_apply,ite_mul,zero_mul,←sum_filter]
  refine sum_bij (fun j _ => j.val/p) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2.2)
  · intro j hj k hk he
    have eq := (mem_filter.mp hj).2.1.trans (mem_filter.mp hk).2.1.symm
    exact Fin.ext (by
      have h := Nat.mod_add_div j.val p
      rw [he,eq,Nat.mod_add_div] at h
      exact h.symm)
  · intro h hh
    have hi : h ≤ i.val/p := Nat.le_of_lt_succ (mem_range.mp hh)
    let j : Fin n := ⟨i.val%p + p*h,by
      have a := Nat.add_le_add_left (Nat.mul_le_mul_left p hi) (i.val%p)
      rw [Nat.mod_add_div] at a
      exact a.trans_lt i.isLt⟩
    have eq : j.val / p = h := by
      dsimp [j]
      rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (Nat.mod_lt _ hp),zero_add]
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_,eq.le.trans hi⟩,eq⟩
    simp [j,Nat.add_mul_mod_self_left]
  · intro j hj
    rw [(mem_filter.mp hj).2.1]

end BipartiteRank.Period
