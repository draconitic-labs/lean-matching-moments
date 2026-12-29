module
public import Matching.Powers
import Mathlib.Tactic.Linarith

/-!
# The minimum-weight matrix has independent rows
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Layers.Plan
open Finset Module Submodule

variable {N : ℕ} (E : Fin N → Fin N → Prop) [DecidableRel E]
  (B : Bool → Fin N → Prop) [∀ b j, Decidable (B b j)]
  (c : Fin N → Bool) {r : Bool → ℕ}

local notation "κ" => pick c r univ

theorem rows (hc : ∀ i j, E i j ↔ B (c i) j)
    (k : Fin N → ℕ) (i : Fin N) :
    (matrix E (2:ℚ) k).row i = power B (c i) (k i) := by
  ext j
  simp [matrix,power,hc]

theorem allowed (hc : ∀ i j, E i j ↔ B (c i) j)
    (h : Contact (power B) (capacity c) r) {k : Fin N → ℕ}
    (det : (matrix E (2:ℚ) k).det ≠ 0) : Allowed c r k := by
  have grp : Groups E c := fun i j e l ↦ by rw [hc,e,hc]
  refine ⟨separates E c grp det,?_⟩
  intro d
  let s := univ.filter fun i ↦ k i < r (c i) + d
  let M := matrix E (2:ℚ) k
  let w (i : s) := M.row i.val
  have hr : LinearIndependent ℚ w :=
    (Matrix.linearIndependent_rows_of_det_ne_zero det).comp _ Subtype.val_injective
  have sub : span ℚ (Set.range w) ≤ box (power B) (advance r d) := by
    rw [span_le]
    rintro _ ⟨i,rfl⟩
    unfold w M
    rw [rows E B c hc]
    exact in_box _ _ _ (mem_filter.mp i.property).2
  have le := (finrank_mono sub).trans (contact_upper h (power_step B) d)
  rw [finrank_span_eq_card hr,Fintype.card_coe] at le
  exact le

theorem attained (hc : ∀ i j, E i j ↔ B (c i) j)
    (h : Contact (power B) (capacity c) r) (cv : Covers (power B) (capacity c)) :
    (matrix E (2:ℚ) κ).det ≠ 0 := by
  let M := matrix E (2:ℚ) κ
  let S := span ℚ (Set.range M.row)
  have every (i : Fin N) : power B (c i) (κ i) ∈ S := by
    rw [← rows E B c hc]
    exact subset_span ⟨i,rfl⟩
  have initial : box (power B) r ≤ S := by
    apply box_le
    intro b k hk
    obtain ⟨i,rfl,rfl⟩ := low c r h.within b k hk
    exact every i
  let L := (rest c r univ).card
  have stages (d : ℕ) (hd : d ≤ L) : box (power B) (advance r d) ≤ S := by
    induction d with
    | zero => exact initial
    | succ d ih =>
      obtain ⟨i,hi⟩ := high c r d hd
      apply le_trans (together h (power_step B) d (c i))
      rw [single_step]
      refine sup_le (ih (by omega)) ?_
      rw [span_le]
      apply Set.singleton_subset_iff.mpr
      have mem := every i
      rw [hi] at mem
      exact mem
  have top : S = ⊤ := by
    have lo := (contact_lower h cv (power_step B) L).trans (finrank_mono (stages L le_rfl))
    rw [show width r + L = N from sizes c r h.within,min_self] at lo
    apply eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    simpa [Vec] using lo
  have li : LinearIndependent ℚ M.row :=
    linearIndependent_of_top_le_span_of_card_eq_finrank top.ge (by simp)
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp li)))

end BipartiteRank.Layers.Plan
