module

public import Matching.Slice

/-!
# Cofactors with two row types
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Front

open Finset

open Layers Layers.Plan

variable {n : ℕ}

variable (E : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel E]

def usable (j : Fin (n+1)) :=
  E 0 j ∧ ∃ σ, IsPerfectMatching (minor E j) σ

omit [DecidableRel E] in
theorem exists_usable (hpm : ∃ σ, IsPerfectMatching E σ) :
    ∃ j, usable E j := by
  obtain ⟨σ,hσ⟩ := hpm
  have h (i : Fin n) : ∃ l, (σ 0).succAbove l = σ i.succ :=
    Fin.exists_succAbove_eq (σ.injective.ne (Fin.succ_ne_zero i))
  choose f hf using h
  have hi : Function.Injective f := by
    intro i l e
    apply Fin.succ_injective
    apply σ.injective
    rw [← hf,← hf,e]
  let ρ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  refine ⟨σ 0,hσ 0,ρ,fun i ↦ ?_⟩
  change E i.succ ((σ 0).succAbove (f i))
  rw [hf]
  exact hσ _

theorem usable_of_co {y : ℚ} {j : Fin (n+1)} {k : Fin n → ℕ}
    (h : co E y j k ≠ 0) : usable E j := by
  by_cases he : E 0 j
  · rw [co,ite_eq_left he] at h
    have hd := right_ne_zero_of_mul h
    rw [← Matrix.det_transpose, Matrix.det_apply'] at hd
    obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero hd
    refine ⟨he,σ,fun i ↦ ?_⟩
    by_contra hn
    apply hσ
    rw [prod_eq_zero (mem_univ i) (by
      simp [At.atMatrix,hn]),mul_zero]
  exact (h (by rw [co,ite_eq_right he])).elim

def PairRows (F : Fin n → Fin n → Prop) :=
  ∃ (c : Fin n → Bool) (B : Bool → Fin n → Prop), ∀ i l, F i l ↔ B (c i) l

/-- An exponent assignment that survives is forced at the minimum
weighted row sum. The positive shift in row labels matters here. -/
theorem choose_minor {j : Fin (n+1)} (hj : usable E j)
    (hp : PairRows (minor E j)) {y : ℚ} (hy : 1 < y) :
    ∃ m, total m ≤ n.choose 2 ∧ co E y j m ≠ 0 ∧
      ∀ k, co E y j k ≠ 0 → cost k ≤ cost m → k = m := by
  classical
  obtain ⟨he,σ,pm⟩ := hj
  obtain ⟨c,B,hc⟩ := hp
  let f := point y j
  have cv := At.covers B f (point_injective hy j) c σ (fun i ↦ (hc _ _).mp (pm i))
  obtain ⟨r,h⟩ := contact (capacity_sum c) cv (At.power_step B f)
  let m := pick c r univ
  refine ⟨m, (bound c r).trans_eq (Nat.choose_two_right n).symm, ?_, ?_⟩
  · rw [co,ite_eq_left he]
    exact mul_ne_zero (by simp) (At.attained _ B c f hc h cv)
  intro k hk hcost
  rw [co, ite_eq_left he] at hk
  have ok := At.allowed _ B c f hc h (right_ne_zero_of_mul hk)
  have ht : total m ≤ total k := by
    simpa [total,m,tailSum] using tails c r ok 0
  have hw : weight m ≤ weight k := by
    rw [weight_tails,weight_tails]
    exact sum_le_sum fun i _ ↦ tails c r ok _
  unfold cost at hcost
  exact Plan.unique c r ok (show total k = total m by omega) (show weight m = weight k by omega)

theorem two_minors (hpm : ∃ σ, IsPerfectMatching E σ)
    (ht : ∀ j, usable E j → PairRows (minor E j)) {y : ℚ} (hy : 1 < y) :
    ∃ W u, Slice E y (n.choose 2) W u := by
  classical
  have all (j : Fin (n+1)) :
      ∃ m, total m ≤ n.choose 2 ∧ (usable E j → co E y j m ≠ 0 ∧
      ∀ k, co E y j k ≠ 0 → cost k ≤ cost m → k = m) := by
    by_cases hj : usable E j
    · obtain ⟨m,hm,h₁,h₂⟩ := choose_minor E hj (ht j hj) hy
      exact ⟨m, hm,fun _ ↦ ⟨h₁,h₂⟩⟩
    · exact ⟨fun _ ↦ 0,by simp [total],fun h ↦ (hj h).elim⟩
  choose u hu using all
  let s := univ.filter (usable E)
  obtain ⟨i,hi⟩ := exists_usable E hpm
  obtain ⟨l,hl,hm⟩ := exists_min_image s (fun j ↦ cost (u j))
    ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨cost (u l),u,fun j ↦ (hu j).1,?_,l,rfl,
    ((hu l).2 (mem_filter.mp hl).2).1⟩
  intro j k hw hk
  have hj := usable_of_co E hk
  exact ((hu j).2 hj).2 k hk (hw.le.trans (hm j (mem_filter.mpr ⟨mem_univ _, hj⟩)))

/-- Each permitted cofactor may have its own division into two types. -/
theorem rank_of_two_minors (hpm : ∃ σ, IsPerfectMatching E σ)
    (ht : ∀ j, usable E j → PairRows (minor E j)) :
    rank E ≤ (((n+1) * ((n+1)-1) / 2 : ℕ) : ℕ∞) := by
  obtain ⟨W,u,h⟩ := two_minors E hpm ht (base_gt n (n.choose 2))
  rw [← Nat.choose_two_right, Nat.choose_succ_succ, Nat.choose_one_right, add_comm n (n.choose 2)]
  exact h.rank_le

end BipartiteRank.Front
