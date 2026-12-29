module
public import Matching.TwoTypes
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-!
# The proposed bound for biadjacency matrices of rational rank at most two
-/

@[expose] public section
noncomputable section
namespace BipartiteRank
open Matrix

variable {N : ℕ} (E : Fin N → Fin N → Prop) [DecidableRel E]

def adjacency : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦ if E i j then 1 else 0

private theorem interpolate (h : (adjacency E).rank ≤ 2)
    {a b x y : Fin N} (ax : E a x) (bx : ¬ E b x) (by' : E b y) (i j : Fin N) :
    adjacency E i j = adjacency E i x * adjacency E a j +
      (adjacency E i y - adjacency E i x * adjacency E a y) * adjacency E b j := by
  let M := (adjacency E).submatrix ![a,b,i] ![x,y,j]
  have hr : M.rank ≤ 2 := (rank_submatrix_le (adjacency E) _ _).trans h
  have he : M.det = 0 := by
    by_contra hn
    have hu := rank_of_isUnit M ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hn))
    rw [hu,Fintype.card_fin] at hr
    omega
  have aa : adjacency E a x = 1 := by simp [adjacency,ax]
  have ba : adjacency E b x = 0 := by simp [adjacency,bx]
  have bb : adjacency E b y = 1 := by simp [adjacency,by']
  rw [Matrix.det_fin_three] at he
  simp [M,aa,ba,bb] at he
  linear_combination he

/-- A rank-two binary matrix with no zero rows or columns has at most
two distinct rows or at most two distinct columns. Apply the two-type
theorem in the appropriate orientation. -/
theorem rank_of_matrix_rank_le_two (h : (adjacency E).rank ≤ 2)
    (hpm : ∃ σ : Perm N, IsPerfectMatching E σ) :
    rank E ≤ ((N * (N - 1) / 2 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨σ,pm⟩ := hpm
  have col (j : Fin N) : ∃ i, E i j :=
    ⟨σ⁻¹ j,by simpa [Equiv.Perm.coe_inv] using pm (σ⁻¹ j)⟩
  by_cases diff : ∃ a b x, E a x ∧ ¬ E b x
  case neg =>
    push Not at diff
    apply rank_two_types E (fun _ ↦ false) (fun _ j ↦ ∃ i, E i j) _ ⟨σ,pm⟩
    exact fun i j ↦ ⟨fun e ↦ ⟨i,e⟩,fun ⟨a,ha⟩ ↦ diff a i j ha⟩
  obtain ⟨a,b,x,ax,bx⟩ := diff
  let y := σ b
  have by' : E b y := pm b
  have formula := interpolate E h ax bx by'
  have nozero (j : Fin N) (nb : ¬ E b j) : E a j := by
    obtain ⟨i,e⟩ := col j
    by_contra na
    have ff := formula i j
    simp [adjacency,e,na,nb] at ff
  by_cases change : ∃ z, E b z ∧ ¬ (E a z ↔ E a y)
  case neg =>
    push Not at change
    apply rank_two_column_types E (fun j ↦ decide (E b j))
      (fun t i ↦ if t then E i y else E i x) _ ⟨σ,pm⟩
    intro i j
    have f := formula i j
    by_cases bj : E b j
    · have e := change j bj
      simp [adjacency,bj,e] at f
      simp [bj]
      by_cases e1 : E i j <;> by_cases e2 : E i y <;>
        simp [e1,e2] at f ⊢
    · have aj := nozero j bj
      by_cases e1 : E i j <;> by_cases e2 : E i x <;>
        simp [adjacency,bj,aj,e1,e2] at f ⊢
  obtain ⟨z,bz,diff⟩ := change
  have bits (i : Fin N) : E i y ↔ ¬ E i x ∨ E a y := by
    have f := formula i z
    have g := formula i (σ i)
    by_cases ix : E i x
    · by_cases iy : E i y <;> by_cases ay : E a y <;> by_cases az : E a z <;>
        by_cases iz : E i z <;> simp [az,ay] at diff <;>
        norm_num [adjacency,bz,ix,iy,az,ay,iz] at f <;> simp [ix,iy,ay]
    · by_cases iy : E i y <;> simp [adjacency,ix,iy,pm i] at g ⊢
  apply rank_two_types E (fun i ↦ decide (E i x))
    (fun t j ↦ if t then E a j else E b j) _ ⟨σ,pm⟩
  intro i j
  have f := formula i j
  by_cases ix : E i x
  · have eq : E i y ↔ E a y := by simpa [ix] using bits i
    by_cases e1 : E i j <;> by_cases e2 : E a j <;>
      simp [adjacency,ix,eq,e1,e2] at f ⊢
  · have iy := (bits i).mpr (.inl ix)
    by_cases e1 : E i j <;> by_cases e2 : E b j <;>
      simp [adjacency,ix,iy,e1,e2] at f ⊢

end BipartiteRank
