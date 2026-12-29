module

public import Matching.TwoMinors
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Relabeling the rows in reverse order
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Front

open Finset MvPolynomial

variable {N : ℕ} (E : Fin N → Fin N → Prop) [DecidableRel E]

def reflected (i j : Fin N) := E i.rev j

instance reflectedDec : DecidableRel (reflected E) :=
  fun i j ↦ inferInstanceAs (Decidable (E i.rev j))

omit [DecidableRel E] in
theorem reflected_perm (π : Perm N) :
    IsPerfectMatching E π ↔ IsPerfectMatching (reflected E) (π * (Fin.revPerm : Perm N)) := by
  change (∀ i : Fin N, E i (π i)) ↔ (∀ i : Fin N, E i.rev (π i.rev))
  exact ⟨fun h i ↦ h _,fun h i ↦ by simpa using h i.rev⟩

private theorem reflect_f {K : Type*} [Field K] (x y : K) (hx : x ≠ 0) (π : Perm N) :
    (∑ i : Fin N, x^i.val * y^((π * (Fin.revPerm : Perm N)) i).val) =
      x^(N-1) * ∑ i : Fin N, (x⁻¹)^i.val * y^(π i).val := by
  rw [← Equiv.sum_comp (Fin.revPerm : Perm N)
    (fun i : Fin N ↦ x^i.val * y^((π * (Fin.revPerm : Perm N)) i).val), mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.revPerm_apply, Equiv.Perm.mul_apply, Fin.rev_rev, Fin.val_rev]
  rw [show N-(i.val+1) = N-1-i.val by omega, pow_sub₀ x hx (by omega), inv_pow, mul_assoc]

/-- Under row reversal X goes to X⁻¹, with an overall monomial factor and sign. -/
theorem reflected_zero {d : ℕ} (h : g E d = 0) : g (reflected E) d = 0 := by
  let K := FractionRing Poly
  let φ := algebraMap Poly K
  let x := φ (X 0)
  let y := φ (X 1)
  let s := Fin.revPerm (n := N)
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hx : x ≠ 0 := (map_ne_zero_iff φ hinj).mpr (X_ne_zero _)
  let p (i : Fin 2) := if i = 0 then x⁻¹ else y
  let ψ := eval₂Hom (Int.castRingHom K) p
  have iden : (((Equiv.Perm.sign s : ℤ) : K) * (x^(N-1))^d) * ψ (g E d) =
      φ (g (reflected E) d) := by
    rw [g,g,map_sum,map_sum,mul_sum]
    apply sum_equiv (Equiv.mulRight s)
    · intro π
      simp only [matchings,mem_filter,mem_univ,true_and]
      exact reflected_perm E π
    intro π _
    have he : φ (f (π * s)) = x^(N-1) * ψ (f π) := by
      simp only [f,ψ,map_sum,map_mul,map_pow,eval₂Hom_X',show p 0 = x⁻¹ by rfl,
        show p 1 = y by rfl]
      exact reflect_f x y hx π
    change _ = φ ((Equiv.Perm.sign (π*s) : ℤ) • f (π*s)^d)
    rw [map_zsmul,map_zsmul,map_pow,map_pow,he,Equiv.Perm.sign_mul,Units.val_mul]
    simp only [zsmul_eq_mul,Int.cast_mul,mul_pow]
    ring
  apply hinj
  rw [← iden,h,map_zero,mul_zero,map_zero]

theorem rank_reflected : rank E = rank (reflected E) := by
  have eq : {d : ℕ | g E d ≠ 0} = {d : ℕ | g (reflected E) d ≠ 0} := by
    ext d
    apply not_congr
    refine ⟨reflected_zero E,?_⟩
    intro h
    have q := reflected_zero (reflected E) h
    have r : reflected (reflected E) = E := by
      funext i j
      simp [reflected]
    simpa only [r] using q
  rw [rank,rank,eq]

end BipartiteRank.Front
