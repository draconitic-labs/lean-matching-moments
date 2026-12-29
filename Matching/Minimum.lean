module

public import Matching.Exchange
public import Matching.MixedSlice

/-!
# Minimum assignments in an arbitrary graph

Use the actual polynomial in the column coordinate. The budget theorem
holds for each minimum-cost assignment before summing over assignments.
An additional nonvanishing condition is needed after summation.
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Mixed

open Finset Polynomial Front Layers

variable {n : ℕ}

theorem strictly (σ τ : Perm n) (ne : τ ≠ σ) :
    (∑ i, (τ i).val * (σ i).val) < ∑ i, (σ i).val * (σ i).val := by
  have diff : ∃ i, (τ i).val ≠ (σ i).val := by
    by_contra! e
    exact ne (Equiv.ext fun i => Fin.ext (e i))
  obtain ⟨l,hl⟩ := diff
  have w : ∑ i, 2 * ((τ i).val * (σ i).val) <
      ∑ i, ((τ i).val * (τ i).val + (σ i).val * (σ i).val) := by
    apply sum_lt_sum
    · intro i _
      have z := sq_nonneg (((τ i).val : ℤ)-(σ i).val)
      nlinarith
    refine ⟨l,mem_univ _,?_⟩
    have t : ((τ l).val : ℤ)-(σ l).val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl)
    nlinarith [sq_pos_of_ne_zero t]
  have a : ∑ i, (τ i).val * (τ i).val = ∑ i, (σ i).val * (σ i).val :=
    (Equiv.sum_comp τ (fun i => i.val*i.val)).trans (Equiv.sum_comp σ _).symm
  rw [← mul_sum,sum_add_distrib,a] at w
  omega

/-- Give each row its matched column number as exponent. This
assignment exposes the matching at the top power of Y. -/
theorem exposes (E : Fin n → Fin n → Prop) [DecidableRel E]
    {σ : Perm n} (h : IsPerfectMatching E σ) :
    (matrix E (X : YP) (fun i => (σ i).val)).det ≠ 0 := by
  rw [det_expansion]
  simp_rw [prod_pow_eq_pow_sum]
  intro z
  have w := congrArg (fun p : YP => p.coeff (∑ i, (σ i).val * (σ i).val)) z
  simp only [finsetSum_coeff,coeff_zero] at w
  rw [sum_eq_single_of_mem σ (mem_filter.mpr ⟨mem_univ _,h⟩)] at w
  · have nz : (Equiv.Perm.sign σ : ℤ) ≠ 0 := (Equiv.Perm.sign σ).ne_zero
    rw [← map_intCast (Polynomial.C : ℚ →+* YP),coeff_C_mul_X_pow,ite_eq_left rfl] at w
    exact nz (by exact_mod_cast w)
  intro τ _ nd
  rw [← map_intCast (Polynomial.C : ℚ →+* YP),coeff_C_mul_X_pow]
  split
  · have a := strictly σ τ nd
    omega
  rfl

variable (E : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel E]

def First (W : ℕ) : Prop :=
  (∃ j m, cost m = W ∧ cofactor E j m ≠ 0) ∧
  ∀ j m, cost m < W → cofactor E j m = 0

theorem exists_first (h : ∃ σ, IsPerfectMatching E σ) : ∃ W, First E W := by
  classical
  obtain ⟨σ,m⟩ := h
  have z := exposes E m
  rw [expand_zero] at z
  obtain ⟨j,_,c⟩ := exists_ne_zero_of_sum_ne_zero z
  let p (W : ℕ) := ∃ j k, cost k = W ∧ cofactor E j k ≠ 0
  have v : ∃ W, p W := ⟨_,j,_,rfl,left_ne_zero_of_mul c⟩
  exact ⟨Nat.find v,Nat.find_spec v,fun i k a => by
    by_contra ne
    exact Nat.find_min v a ⟨i,k,rfl,ne⟩⟩

def deleted (j : Fin (n+1)) : Exchange.Orbit YP n where
  row i k l := if E i.succ (j.succAbove l) then (X : YP)^((j.succAbove l).val * k) else 0
  move r := LinearMap.mulRight YP
    (fun l : Fin n => (X : YP)^((j.succAbove l).val*r))
  add i k r := by
    funext l
    simp [LinearMap.mulRight_apply, Nat.mul_add,pow_add]

theorem optimal {W : ℕ} (a : First E W) {j : Fin (n+1)} {m : Fin n → ℕ}
    (w : cost m = W) (nz : cofactor E j m ≠ 0) :
    (deleted E j).Best m := by
  have edge : E 0 j := by
    by_contra z
    simp [cofactor,z] at nz
  rw [cofactor,ite_eq_left edge] at nz
  refine ⟨right_ne_zero_of_mul nz,?_⟩
  intro u l
  have eq := a.2 j u (l.trans_eq w)
  rw [cofactor,ite_eq_left edge] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by simp)

theorem block_budget {W : ℕ} (a : First E W) (p : Pair n)
    (nz : block E W p ≠ 0) : p.2 ≤ n.choose 2 := by
  obtain ⟨m,h,q⟩ := exists_ne_zero_of_sum_ne_zero nz
  unfold amp at q
  split at q
  next w =>
    have t : total m = p.2 := (mem_piAntidiag.mp h).1
    rw [←t]
    exact Exchange.Orbit.budget (optimal E a w (right_ne_zero_of_mul q))
  contradiction

/-- At the first weight, it suffices that one to n+1 pairs
(deleted column, total degree) survive aggregation. -/
theorem rank_of_first {W : ℕ} (a : First E W)
    (hit : ∃ p, block E W p ≠ 0)
    (count : (sliceSet E W ((n+1).choose 2)).card ≤ n+1) :
    rank E ≤ (((n+1)*((n+1)-1)/2 : ℕ) : ℕ∞) := by
  have add : (n+1).choose 2 = n + n.choose 2 := by
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
  obtain ⟨p,m⟩ := hit
  have l := block_budget E a p m
  rw [←Nat.choose_two_right]
  apply rank_of_mixed E (W:=W) (h:=n.choose 2) _ (by omega)
  exact ⟨p,mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr (by omega)⟩,m⟩,l⟩

/-- Different assignments can tie within a cofactor. It suffices
that its nonzero combined contribution has only one total degree. -/
theorem rank_of_one_degree {W : ℕ} (a : First E W)
    (hit : ∃ p, block E W p ≠ 0)
    (one : ∀ j d e, block E W (j,d) ≠ 0 → block E W (j,e) ≠ 0 → d = e) :
    rank E ≤ (((n+1)*((n+1)-1)/2 : ℕ) : ℕ∞) := by
  apply rank_of_first E a hit
  rw [←Fintype.card_fin (n+1),←card_univ]
  apply card_le_card_of_injOn Prod.fst (fun p _ => mem_univ _)
  rintro ⟨j,d⟩ m ⟨k,e⟩ l (h : j = k)
  subst k
  exact Prod.ext rfl (one j d e (mem_filter.mp m).2 (mem_filter.mp l).2)

end BipartiteRank.Mixed
