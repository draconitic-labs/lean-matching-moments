module
public import Matching.Box
import Mathlib.Tactic.Linarith

/-!
# The first dependent pair of initial segments
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Layers.Plan
open Finset Module Submodule
variable {N : ℕ} {v : Sequence N} {p : Bool → ℕ}
  {T : Vec N →ₗ[ℚ] Vec N}

structure Contact (v : Sequence N) (p r : Bool → ℕ) : Prop where
  within : ∀ b, r b ≤ p b
  initial : finrank ℚ (box v r) = width r
  together : ∀ b, box v (advance r 1) ≤ box v (step r b)

theorem contact (hp : width p = N) (cv : Covers v p)
    (ht : ∀ b k, T (v b k) = v b (k+1)) : ∃ r, Contact v p r := by
  classical
  by_cases top : finrank ℚ (box v p) = width p
  · refine ⟨p,fun _ ↦ le_rfl,top,fun b ↦ ?_⟩
    have he : box v p = ⊤ := eq_top_of_finrank_eq (by simp [Vec,top,hp])
    exact le_trans (le_top.trans he.ge) (box_mono _ fun i ↦ by unfold step; split <;> omega)
  let bad (d : ℕ) := ∃ s : Bool → ℕ, width s = d ∧
    (∀ b, s b ≤ p b) ∧ finrank ℚ (box v s) < width s
  have hbad : ∃ d, bad d := ⟨width p,p,rfl,fun _ ↦ le_rfl,lt_of_le_of_ne (box_dim v p) top⟩
  obtain ⟨s,eq,hs,dim⟩ := Nat.find_spec hbad
  have good (u : Bool → ℕ) (hu : ∀ b, u b ≤ s b) (lt : width u < width s) :
      finrank ℚ (box v u) = width u := by
    refine le_antisymm (box_dim v u) (le_of_not_gt fun le ↦ ?_)
    exact Nat.find_min hbad (lt.trans_eq eq)
      ⟨u,rfl,fun i ↦ (hu i).trans (hs i),le⟩
  have span_eq (u : Bool → ℕ) (hu : ∀ b, u b ≤ s b) (lt : width u + 1 = width s) :
      box v s = box v u := by
    refine (eq_of_le_of_finrank_le (box_mono v hu) ?_).symm
    rw [good u hu (by omega)]
    omega
  have pos (b : Bool) : 0 < s b := by
    by_contra! h0
    let u (i : Bool) := s i - 1
    have hu (i : Bool) : u i ≤ s i := Nat.sub_le _ _
    have hl : width u + 1 = width s := by
      unfold width at *
      unfold u
      cases b <;> omega
    have he := span_eq u hu hl
    have map : (box v s).map T ≤ box v s := by
      conv_lhs => rw [he]
      rw [map_le_iff_le_comap]
      apply box_le
      intro i k hk
      rw [mem_comap,ht]
      apply in_box
      unfold u at hk
      omega
    have hp' : 0 < s (!b) := by
      unfold width at dim
      cases b <;> simp <;> omega
    have full := stable v T ht _ map (!b) (in_box v s (!b) hp')
    have a := cv.one _ (!b) full
    have b' := hs (!b)
    unfold width at dim
    cases b <;> simp at a b' <;> omega
  let r (i : Bool) := s i - 1
  have hl := pos true
  have hr := pos false
  have sub (b : Bool) : r b ≤ s b := Nat.sub_le _ _
  refine ⟨r,fun i ↦ (sub i).trans (hs i),
    good r sub (by unfold width r; omega),?_⟩
  have e : advance r 1 = s := by
    funext b
    have := pos b
    unfold advance r
    omega
  intro b
  rw [e]
  apply le_of_eq
  apply span_eq
  · intro i
    have := pos i
    unfold step r
    split <;> omega
  · cases b <;> simp [width,step,r] <;> omega

variable {r : Bool → ℕ}

theorem together (h : Contact v p r) (ht : ∀ b k, T (v b k) = v b (k+1)) (d : ℕ) (b : Bool) :
    box v (advance r (d+1)) ≤ box v (step (advance r d) b) := by
  induction d with
  | zero => exact h.together b
  | succ d ih =>
    let s := step (advance r (d+1)) b
    apply box_le
    intro i k hk
    cases k with
    | zero =>
      exact in_box v _ i (by simp only [step,advance]; split <;> omega)
    | succ k =>
      have hx : v i k ∈ box v (advance r (d+1)) := by
        apply in_box
        unfold advance at *
        omega
      rw [← ht]
      have hm := map_box v (step (advance r d) b) T ht
      have eq : advance (step (advance r d) b) 1 = s := by
        funext q
        simp only [s,advance,step]
        split <;> omega
      rw [eq] at hm
      exact hm (mem_map_of_mem (ih hx))

theorem contact_upper (h : Contact v p r) (ht : ∀ b k, T (v b k) = v b (k+1)) (d : ℕ) :
    finrank ℚ (box v (advance r d)) ≤ width r + d := by
  induction d with
  | zero => exact h.initial.le
  | succ d ih =>
    have le := finrank_mono (together h ht d true)
    exact le.trans ((step_dim v _ true).trans (by omega))

theorem contact_lower (h : Contact v p r) (cv : Covers v p)
    (ht : ∀ b k, T (v b k) = v b (k+1)) (d : ℕ) :
    min N (width r + d) ≤ finrank ℚ (box v (advance r d)) := by
  induction d with
  | zero => exact (min_le_right _ _).trans h.initial.ge
  | succ d ih =>
    have sub : box v (advance r d) ≤ box v (advance r (d+1)) :=
      box_mono v (by intro i; unfold advance; omega)
    rcases sub.eq_or_lt with he|lt
    · have hm := map_box v (advance r d) T ht
      rw [show advance (advance r d) 1 = advance r (d+1) from rfl,he] at hm
      have full := cv.all (box v (advance r (d+1))) fun b ↦
        stable v T ht _ hm b (in_box v _ b (by unfold advance; omega))
      rw [full,finrank_top]
      simp [Vec]
    · have := finrank_lt_finrank_of_lt lt
      omega

end BipartiteRank.Layers.Plan
