module

public import Matching.TwoTypes
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Separated bases and bounded coefficient changes
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Front

open Finset

variable {n : ℕ}

def Near (f : Fin (n+1) → ℚ) (B : ℚ) (j : Fin (n+1)) : Prop :=
  ∀ i, f i ≤ B * f j

/-- Cancellation forces at least two different indices near the largest term. -/
theorem another {f t : Fin (n+1) → ℚ} {K B : ℚ}
    (hK : 1 ≤ K) (hB : (n+1:ℚ)*K ≤ B) (hp : ∃ i, 0 < f i)
    (hl : ∀ i, f i ≤ |t i|) (hu : ∀ i, |t i| ≤ K * f i)
    (hz : ∑ i, t i = 0) (a : Fin (n+1)) :
    ∃ j, j ≠ a ∧ Near f B j := by
  obtain ⟨b, _, hb⟩ := exists_max_image univ f univ_nonempty
  have hmax (i) := hb i (mem_univ i)
  obtain ⟨z,hz'⟩ := hp
  have hpos := hz'.trans_le (hmax z)
  have hb1 : 1 ≤ B := hK.trans ((le_mul_of_one_le_left (by linarith : 0 ≤ K)
    (by simp : (1:ℚ) ≤ n+1)).trans hB)
  by_cases e : b = a
  · subst b
    let s := (univ : Finset (Fin (n+1))).erase a
    have hh : ∑ i ∈ s, t i = -t a :=
      eq_neg_of_add_eq_zero_left ((sum_erase_add _ _ (mem_univ a)).trans hz)
    have hs : f a ≤ ∑ i ∈ s, |t i| := by
      have he := abs_sum_le_sum_abs t s
      rw [hh, abs_neg] at he
      exact (hl a).trans he
    have hn : s.Nonempty := by
      by_contra! h
      rw [h, sum_empty] at hs
      exact hpos.not_ge hs
    obtain ⟨j,hj,hm⟩ := exists_max_image s f hn
    have hf : 0 ≤ f j := nonneg_of_mul_nonneg_right
      ((abs_nonneg _).trans (hu j)) (by linarith : 0 < K)
    refine ⟨j,(mem_erase.mp hj).1,fun i ↦ ?_⟩
    calc
      f i ≤ f a := hmax i
      _ ≤ ∑ x ∈ s, |t x| := hs
      _ ≤ ∑ _x ∈ s, K * f j := sum_le_sum fun x hx ↦
        (hu x).trans (mul_le_mul_of_nonneg_left (hm x hx) (by linarith))
      _ = (s.card : ℚ) * K * f j := by rw [sum_const,nsmul_eq_mul,mul_assoc]
      _ ≤ B * f j := by
        have hs' : (s.card : ℚ) ≤ n + 1 := by
          exact_mod_cast (card_le_univ s).trans_eq (Fintype.card_fin _)
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hs' (by linarith : 0 ≤ K)).trans hB) hf
  exact ⟨b,e,fun i ↦ (hmax i).trans (le_mul_of_one_le_left hpos.le hb1)⟩

def mass (y : ℚ) (a : Fin (n+1) → ℚ) (r : ℕ) (j : Fin (n+1)) : ℚ :=
  |a j| * (y^j.val)^r

theorem mass_pos {y : ℚ} {a : Fin (n+1) → ℚ} (hy : 1 < y)
    (ha : ∃ j, a j ≠ 0) (r : ℕ) : ∃ j, 0 < mass y a r j := by
  obtain ⟨j,hj⟩ := ha
  exact ⟨j,mul_pos (abs_pos.mpr hj) (pow_pos (pow_pos (by linarith) _) _)⟩

theorem move {y B : ℚ} {a : Fin (n+1) → ℚ} {r : ℕ} {i j : Fin (n+1)}
    (hb : 0 < B) (hy : 1 < y) (hgap : B*B < y) (ha : ∃ l, a l ≠ 0)
    (hi : Near (mass y a r) B i) (hj : Near (mass y a (r+1)) B j) : i ≤ j := by
  by_contra! hji
  have hp : 0 < y := by linarith
  obtain ⟨z,hz⟩ := mass_pos hy ha r
  have hpos : 0 < mass y a r i := pos_of_mul_pos_right (hz.trans_le (hi z)) hb.le
  have he (u : Fin (n+1)) : mass y a (r+1) u = mass y a r u * y^u.val := by
    rw [mass, mass, pow_succ, mul_assoc]
  have h := hj i
  rw [he,he] at h
  have hlt : B*B*y^j.val < y^i.val := by
    apply (mul_lt_mul_of_pos_right hgap (by positivity : 0 < y^j.val)).trans_le
    rw [← pow_succ']
    exact pow_le_pow_right₀ hy.le hji
  apply h.not_gt
  calc
    _ ≤ B * (B * mass y a r i * y^j.val) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hi j) (by positivity)) hb.le
    _ = mass y a r i * (B*B*y^j.val) := by ring
    _ < _ := mul_lt_mul_of_pos_left hlt hpos

def budget (n M : ℕ) : ℚ := (n+1:ℚ) * 2^(M+n)

def base (n M : ℕ) : ℚ := 2 + budget n M * budget n M

theorem base_gt (n M : ℕ) : 1 < base n M := by
  unfold base
  nlinarith [sq_nonneg (budget n M)]

/-- The same base works simultaneously for all choices of the integer delays.
At every vanishing sum, two different indices have to be near the maximum.
The next such pair starts at or above the larger index of the preceding pair. -/
theorem separated (M : ℕ) (a : Fin (n+1) → ℚ) (d : Fin (n+1) → ℕ)
    (ha : ∃ j, a j ≠ 0) (hd : ∀ j, d j ≤ M) :
    ∃ r, M ≤ r ∧ r ≤ M+n ∧
      ∑ j, a j * (base n M ^ j.val)^r * (r.choose (d j) : ℚ) ≠ 0 := by
  by_contra! hz
  let y := base n M
  let B := budget n M
  have hb : 0 < B := by unfold B budget; positivity
  have hy : 1 < y := base_gt n M
  have hp : 0 < y := by linarith
  have gap : B*B < y := by unfold y B base; linarith
  have two (r : ℕ) (hr : M ≤ r) (hr' : r ≤ M+n) (i : Fin (n+1)) :
      ∃ j, j ≠ i ∧ Near (mass y a r) B j := by
    let t (j : Fin (n+1)) := a j * (y^j.val)^r * (r.choose (d j) : ℚ)
    have he (j) : |t j| = mass y a r j * (r.choose (d j) : ℚ) := by
      unfold t mass
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (y^j.val)^r),
        abs_of_nonneg (by positivity : 0 ≤ (r.choose (d j) : ℚ))]
    apply another (t := t) (K := 2^(M+n)) (one_le_pow₀ (by norm_num)) le_rfl
      (mass_pos hy ha r) _ _ (hz r hr hr') i
    · intro j
      rw [he]
      apply le_mul_of_one_le_right (by unfold mass; positivity)
      exact_mod_cast Nat.choose_pos ((hd j).trans hr)
    · intro j
      rw [he,mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by unfold mass; positivity)
      exact_mod_cast (Nat.choose_le_two_pow r (d j)).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) hr')
  have lower (l : ℕ) (hl : l ≤ n) (j : Fin (n+1)) (hj : Near (mass y a (M+l)) B j) :
      l ≤ j.val := by
    induction l generalizing j with
    | zero => omega
    | succ l ih =>
      obtain ⟨i,hi,h₁⟩ := two (M+l) (by omega) (by omega) ⟨l,by omega⟩
      have h₂ := ih (by omega) i h₁
      have h₃ : i ≤ j := move hb hy gap ha h₁ hj
      have h₄ : i.val ≠ l := fun h => hi (Fin.ext h)
      change i.val ≤ j.val at h₃
      omega
  obtain ⟨j,hj,h⟩ := two (M+n) (by omega) le_rfl (Fin.last n)
  exact hj (Fin.ext (show j.val = n by have := lower n le_rfl j h; omega))

end BipartiteRank.Front
