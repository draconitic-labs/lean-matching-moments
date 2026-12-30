module

public import Matching.Fourier
public import Matching.MinusRoots
import Mathlib.Tactic

/-!
# A Fourier test at n+1

Average the lifted energies over the conjugates before bounding the
determinant norm. For n+1 prime, nonvanishing at one primitive root
suffices. No assumption on the number of holes is required for this test.
-/

@[expose] public section
noncomputable section
open Matrix Finset Polynomial
namespace BipartiteRank.Fourier
variable {n : ℕ}

theorem root_transport {u v : ℂ} (hu : IsPrimitiveRoot u (n+1))
    (hv : IsPrimitiveRoot v (n+1)) (P : ℤ[X])
    (h : P.eval₂ (Int.castRingHom ℂ) u = 0) :
    P.eval₂ (Int.castRingHom ℂ) v = 0 := by
  change aeval v P = 0
  rw [minpoly.isIntegrallyClosed_dvd_iff (hv.isIntegral (by omega)),
    ← cyclotomic_eq_minpoly hv (by omega), cyclotomic_eq_minpoly hu (by omega)]
  exact minpoly.isIntegrallyClosed_dvd (hu.isIntegral (by omega)) h

lemma prod_average {ι : Type*} (s : Finset ι) (hs : 0 < s.card)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (t : ℝ)
    (ht : ∑ i ∈ s, a i ≤ (s.card:ℝ)*t) :
    ∏ i ∈ s, a i ≤ t^s.card := by
  have hp : (0:ℝ) < s.card := by exact_mod_cast hs
  have h := Real.geom_mean_le_arith_mean s (fun _ => (1:ℝ)) a
    (by simp) (by simpa using hp) (fun i _ => ha i)
  simp only [Real.rpow_one,sum_const,nsmul_eq_mul,mul_one,one_mul] at h
  have hprod : 0 ≤ ∏ i ∈ s, a i := prod_nonneg fun i _ => ha i
  have u := h.trans ((div_le_iff₀ hp).mpr (by rwa [mul_comm t]))
  have g := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) u s.card
  rwa [Real.rpow_inv_natCast_pow hprod hs.ne'] at g

variable (E : Fin n → Fin n → Prop) [DecidableRel E]

theorem conjugate_bound (hp : (n+1).Prime) :
    (∏ z ∈ primitiveRoots (n+1) ℂ, ‖(masked E z).det‖^2)
      ≤ ((n:ℝ)+1)^(n*(n-1)) := by
  let s := primitiveRoots (n+1) ℂ
  have cs : s.card = n := card_roots hp
  have hn : 0 < n := by have := hp.one_lt; omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  let a (z : ℂ) := extraAt E z / n
  have pa (z : ℂ) : 0 ≤ a z := by
    apply div_nonneg _ hnr.le
    unfold extraAt extra
    exact sum_nonneg fun i _ =>
      add_nonneg (sum_nonneg fun j _ => sq_nonneg _) (sq_nonneg _)
  have sa : ∑ z ∈ s, a z ≤ s.card * ((n:ℝ)+1) := by
    unfold a
    rw [← sum_div, cs, div_le_iff₀ hnr]
    exact (sum_extra E hp).trans (le_of_eq (by ring))
  have bound : ∏ z ∈ s, a z ≤ ((n:ℝ)+1)^n := by
    simpa only [cs] using prod_average s (cs.symm ▸ hn) a pa _ sa
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((n:ℝ)+1)^n by positivity)
  calc
    _ = ∏ z ∈ s, (((n:ℝ)+1) * ‖(masked E z).det‖^2) := by
      rw [prod_mul_distrib,prod_const,cs]
    _ ≤ ∏ z ∈ s, (a z)^n := by
      apply prod_le_prod₀ (fun i _ => by positivity)
      intro z hz
      have hu := ((mem_primitiveRoots hp.pos).mp hz).norm'_eq_one hp.ne_zero
      apply extra_det hn _ (fun j => z^j.val) (fun j => by simp [hu])
      change extraAt E z ≤ (n:ℝ) * (extraAt E z / n)
      rw [mul_div_cancel₀ _ hnr.ne']
    _ = (∏ z ∈ s, a z)^n := prod_pow _ _ _
    _ ≤ (((n:ℝ)+1)^n)^n := pow_le_pow_left₀ (prod_nonneg fun i _ => pa i) bound n
    _ = ((n:ℝ)+1)^n * ((n:ℝ)+1)^(n*(n-1)) := by
      rw [← pow_mul,← pow_add,show n+n*(n-1) = n*n by
        have := Nat.mul_sub_left_distrib n n 1
        rw [Nat.mul_one] at this
        have : n ≤ n*n := by nlinarith
        omega]

/-- A test for every order one below a prime. -/
theorem rank_one_less (hp : (n+1).Prime)
    {v : ℂ} (hv : IsPrimitiveRoot v (n+1)) (hne : (masked E v).det ≠ 0) :
    rank E ≤ ((n.choose 2 : ℕ) : ℕ∞) := by
  by_contra h
  have hz : ∀ m ≤ n.choose 2, g E m = 0 :=
    fun _ hm => by_contra fun g' => h (rank_le_of_ne E hm g')
  obtain ⟨a,ha⟩ := product_factor hp (vanish E hz)
  have hapos : a ≠ 0 := by
    intro ha0
    rw [ha0, Int.cast_zero,mul_zero] at ha
    obtain ⟨u,hu,hzero⟩ := prod_eq_zero_iff.mp ha
    exact hne ((determinant E v).symm.trans
      (root_transport ((mem_primitiveRoots hp.pos).mp hu) hv _ hzero))
  have hnorm : 1 ≤ ‖(a:ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast (Int.one_le_abs hapos)
  have lower : ((n:ℝ)+1)^(n.choose 2+1) ≤
      ‖∏ z ∈ primitiveRoots (n+1) ℂ, (generating E).eval₂ (Int.castRingHom ℂ) z‖ := by
    rw [ha,norm_mul,norm_pow,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
    exact le_mul_of_one_le_right (by positivity) hnorm
  have b := pow_le_pow_left₀ (by positivity) lower 2
  rw [norm_prod,← prod_pow] at b
  simp only [determinant] at b
  rw [← pow_mul] at b
  refine (pow_lt_pow_right₀ (show 1 < (n:ℝ)+1 by exact_mod_cast hp.one_lt)
    (show n*(n-1) < (n.choose 2+1)*2 by rw [Nat.choose_two_right]; omega)).not_ge ?_
  exact b.trans (conjugate_bound E hp)

end BipartiteRank.Fourier
