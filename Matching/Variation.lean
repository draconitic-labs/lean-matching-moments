module

public import Matching.Slice

/-!
# Zeros of sparse sums in the binomial basis

The successive samples may vanish at consecutive integers. Weak sign
changes, starting from a strict sign, count that case too. A weighted
difference kills the lowest binomial and preserves all higher indices.
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Mixed
open Finset

def Zig (f : ℕ → ℚ) : ℕ → ℕ → Prop
 | 0, _ => True
 | k+1, p => ∃ q, p < q ∧ f q ≤ 0 ∧ Zig (-f) k q

theorem Zig.earlier {f : ℕ → ℚ} {m p q : ℕ} (z : Zig f m q) (h : p ≤ q) :
    Zig f m p := by
  cases m with
  | zero => trivial
  | succ m =>
    obtain ⟨r,a,b,c⟩ := z
    exact ⟨r,h.trans_lt a,b,c⟩

def diff (h : ℕ) (f : ℕ → ℚ) (r : ℕ) :=
  ((r:ℚ)-h)*f r - r*f (r-1)

theorem diff_neg (h : ℕ) (f : ℕ → ℚ) : diff h (-f) = -diff h f := by
  funext r
  simp [diff]
  ring

theorem diff_drop {f : ℕ → ℚ} {h p q : ℕ}
    (hp : h ≤ p) (hpq : p < q) (pb : 0 ≤ f p) (qb : f q ≤ 0) :
    ∃ r, p < r ∧ r ≤ q ∧ diff h f r ≤ 0 ∧ (0 < f p → diff h f r < 0) := by
  have k : ∃ r, p < r ∧ f r ≤ 0 := ⟨q,hpq,qb⟩
  let r := Nat.find k
  obtain ⟨l,b⟩ : p < r ∧ f r ≤ 0 := Nat.find_spec k
  have s : p < r-1 → 0 < f (r-1) :=
    fun m => lt_of_not_ge fun c => Nat.find_min k (show r-1<r by omega) ⟨m,c⟩
  have t : 0 ≤ f (r-1) ∧ (0 < f p → 0 < f (r-1)) := by
    rcases (show p ≤ r-1 by omega).eq_or_lt with e|e
    · rwa [←e, imp_self, and_true]
    exact ⟨(s e).le,fun _ => s e⟩
  have a : 0 ≤ (r:ℚ)-h := sub_nonneg.mpr (by exact_mod_cast hp.trans l.le)
  have z : (0:ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  refine ⟨r,l,Nat.find_min' k ⟨hpq,qb⟩,?_,fun d => ?_⟩
  · exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos a b).trans (mul_nonneg z.le t.1))
  · exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos a b).trans_lt (mul_pos z (t.2 d)))

theorem zig_diff {f : ℕ → ℚ} {h p m : ℕ} (hp : h ≤ p) (pb : 0 ≤ f p) (v : Zig f m p) :
    Zig (diff h f) m p := by
  induction m generalizing p f with
  | zero => trivial
  | succ m ih =>
    obtain ⟨q,l,b,u⟩ := v
    obtain ⟨r,s,t,a,_⟩ := diff_drop hp l pb b
    refine ⟨r,s,a,?_⟩
    rw [←diff_neg]
    exact (ih (hp.trans l.le) (neg_nonneg.mpr b) u).earlier t

theorem zig_short {f : ℕ → ℚ} {h p m : ℕ} (hp : h ≤ p) (pb : 0 < f p)
    (v : Zig f (m+1) p) :
    ∃ r, h ≤ r ∧ 0 < (-diff h f) r ∧ Zig (-diff h f) m r := by
  obtain ⟨q,l,b,u⟩ := v
  obtain ⟨r,s,t,_,a⟩ := diff_drop hp l pb.le b
  refine ⟨r,hp.trans s.le,neg_pos.mpr (a pb),?_⟩
  rw [←diff_neg]
  exact (zig_diff (hp.trans l.le) (neg_nonneg.mpr b) u).earlier t

theorem pascal {r : ℕ} (hr : 0 < r) (d : ℕ) :
    (r:ℚ) * ((r-1).choose d : ℚ) = ((r:ℚ)-d)*(r.choose d : ℚ) := by
  cases r with
  | zero => omega
  | succ k =>
    by_cases h : d ≤ k+1
    · have u := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_mul_succ_eq k d)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h, mul_comm, mul_comm _ (↑(k+1:ℕ)-(d:ℚ))] at u
      simpa only [Nat.add_sub_cancel] using u
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp

variable {α : Type} (d : α → ℕ)

def bin (s : Finset α) (a : α → ℚ) (r : ℕ) :=
  ∑ i ∈ s, a i * (r.choose (d i) : ℚ)

theorem drop_one [DecidableEq α] (s : Finset α) (a : α → ℚ) (i : α) :
    -diff (d i) (bin d s a) = bin d (s.erase i) (fun j => ((d i:ℚ)-d j)*a j) := by
  funext r
  simp only [Pi.neg_apply, diff, bin, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
  rw [sum_subset (erase_subset i s) (f:=fun j => ((d i:ℚ)-d j)*a j*(r.choose (d j):ℚ))
    (by intro j b c; have : j=i := by grind
        simp [this])]
  refine sum_congr rfl fun j _ => ?_
  by_cases hr : 0 < r
  · have hc := congrArg (fun z : ℚ => a j * z) (pascal hr (d j))
    linarith
  have e : r = 0 := by omega
  subst r
  cases h : d j with
  | zero => simp
  | succ z => simp

theorem zig_lt (s : Finset α) (a : α → ℚ) {p k : ℕ}
    (e : 0 < bin d s a p) (z : Zig (bin d s a) k p) : k < s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing a p k with
  | _ s ih =>
    have m : ∃ i ∈ s, d i ≤ p := by
      by_contra! h
      have t : bin d s a p = 0 := sum_eq_zero fun i hi => by
        rw [Nat.choose_eq_zero_of_lt (h i hi)]
        simp
      exact e.ne' t
    obtain ⟨i,hi,b⟩ := m
    cases k with
    | zero => exact card_pos.mpr ⟨i,hi⟩
    | succ k =>
      obtain ⟨r,_,hr,hz⟩ := zig_short b e z
      rw [drop_one] at hr hz
      have := ih _ (erase_ssubset hi) _ hr hz
      rw [card_erase_of_mem hi] at this
      omega

theorem zero_zig (s : Finset ℕ) (f : ℕ → ℚ) {p : ℕ}
    (h : ∀ r ∈ s, p < r) (v : ∀ r ∈ s, f r = 0) : Zig f s.card p := by
  induction s using Finset.strongInductionOn generalizing f p with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|e
    · subst s; exact True.intro
    let q := s.min' e
    have m : q ∈ s := min'_mem s e
    rw [←card_erase_add_one m]
    refine ⟨q,h q m,(v q m).le,ih _ (erase_ssubset m) (-f) ?_ ?_⟩
    · intro r j
      obtain ⟨n,b⟩ := mem_erase.mp j
      exact lt_of_le_of_ne (min'_le _ _ b) (Ne.symm n)
    intro r j
    simp [v r (mem_of_mem_erase j)]

/-- A nonzero term is already active at every sample. No condition is
placed on the gaps between the remaining binomial indices. -/
theorem sparse_zeros (s : Finset α) (a : α → ℚ) (T : Finset ℕ)
    (inj : Set.InjOn d s) (nz : ∀ i ∈ s, a i ≠ 0)
    (ne : s.Nonempty) (active : ∀ r ∈ T, ∃ i ∈ s, d i ≤ r)
    (roots : ∀ r ∈ T, bin d s a r = 0) : T.card < s.card := by
  obtain ⟨i,h,m⟩ := s.exists_min_image d ne
  have at_i : bin d s a (d i) = a i := by
    unfold bin
    rw [sum_eq_single_of_mem i h]
    · simp
    intro j hj l
    have u := lt_of_le_of_ne (m j hj) (fun e => l (inj hj h e.symm))
    simp [Nat.choose_eq_zero_of_lt u]
  have l : ∀ r ∈ T, d i < r := by
    intro r hr
    obtain ⟨j,b,c⟩ := active r hr
    refine lt_of_le_of_ne ((m j b).trans c) ?_
    rintro rfl
    exact nz _ h (at_i.symm.trans (roots _ hr))
  rcases (nz i h).lt_or_gt with u|u
  · have neg : bin d s (-a) = -bin d s a := by
      funext r
      simp [bin]
    apply zig_lt d s (-a) (p:=d i)
    · rw [neg,Pi.neg_apply,at_i]
      exact neg_pos.mpr u
    exact zero_zig T _ l fun r hr => by simp [neg, roots r hr]
  exact zig_lt d s a (at_i.symm ▸ u) (zero_zig T _ l roots)

end BipartiteRank.Mixed
