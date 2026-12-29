module
public import Matching.Contact
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith

/-!
# Column coordinates at distinct rational points

The supporting coordinates of a type span a coordinate subspace.
Its dimension is at least the number of rows of that type because
their matching partners are distinct.
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Layers.Plan
open Finset Module Submodule Matrix

variable {N : ℕ} (B : Bool → Fin N → Prop) [∀ b j, Decidable (B b j)]

namespace At

variable (f : Fin N → ℚ)

def power (b : Bool) (k : ℕ) (j : Fin N) : ℚ :=
  if B b j then f j ^ k else 0

def up : Vec N →ₗ[ℚ] Vec N where
  toFun w j := f j * w j
  map_add' x y := by ext j; simp [mul_add]
  map_smul' a x := by ext j; simp [mul_left_comm]

theorem power_step (b : Bool) (k : ℕ) :
    up f (power B f b k) = power B f b (k+1) := by
  ext j
  by_cases he : B b j <;> simp [power,up,he,pow_succ,mul_comm]

theorem coordinate (inj : Function.Injective f) (S : Space N) (b : Bool)
    (h : ∀ k, power B f b k ∈ S) (j : Fin N) (hb : B b j) :
    Pi.basisFun ℚ (Fin N) j ∈ S := by
  let D : Vec N →ₗ[ℚ] Vec N := {
    toFun := fun x i ↦ if B b i then x i else 0
    map_add' := fun x y ↦ by ext i; by_cases hi : B b i <;> simp [hi]
    map_smul' := fun a x ↦ by ext i; by_cases hi : B b i <;> simp [hi] }
  let M := (vandermonde f).transpose
  have det : M.det ≠ 0 := by
    rw [show M = (vandermonde f).transpose from rfl,det_transpose]
    exact det_vandermonde_ne_zero_iff.mpr inj
  have top : span ℚ (Set.range M.row) = ⊤ := by
    apply eq_top_of_finrank_eq
    rw [finrank_span_eq_card (linearIndependent_rows_of_det_ne_zero det),finrank_pi]
  have le : span ℚ (Set.range M.row) ≤ S.comap D := by
    rw [span_le]
    rintro _ ⟨i,rfl⟩
    have e : D (M.row i) = power B f b i.val := by
      ext l
      simp [D,M,vandermonde_apply,power]
    exact (mem_comap.mpr (e ▸ h i.val))
  have hmem : D (Pi.basisFun ℚ (Fin N) j) ∈ S :=
    le (by rw [top]; exact mem_top)
  have he : D (Pi.basisFun ℚ (Fin N) j) = Pi.basisFun ℚ (Fin N) j := by
    ext i
    by_cases e : i = j
    · subst i
      simp [D,hb]
    · simp [D,Pi.basisFun_apply,e]
  rwa [he] at hmem

theorem covers (inj : Function.Injective f) (c : Fin N → Bool) (σ : Perm N)
    (pm : ∀ i, B (c i) (σ i)) :
    Covers (power B f) (capacity c) := by
  constructor
  · intro S b h
    let a := part c univ b
    let g (i : a) := σ i.val
    let w := Pi.basisFun ℚ (Fin N)
    have hi : Function.Injective g := σ.injective.comp Subtype.val_injective
    have hr : LinearIndependent ℚ (fun i : a ↦ w (g i)) := w.linearIndependent.comp g hi
    have sub : span ℚ (Set.range (fun i : a ↦ w (g i))) ≤ S := by
      rw [span_le]
      rintro _ ⟨i,rfl⟩
      exact coordinate B f inj S b h (g i) (by
        have h1 := (mem_filter.mp i.property).2
        rw [← h1]
        exact pm i.val)
    have hd := finrank_mono sub
    rw [finrank_span_eq_card hr, Fintype.card_coe] at hd
    exact hd
  · intro S h
    apply top_unique
    rw [← (Pi.basisFun ℚ (Fin N)).span_eq,span_le]
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact coordinate B f inj S (c i) (h _) (σ i) (pm i)

end At

def binary (j : Fin N) : ℚ := 2 ^ j.val

theorem binary_injective : Function.Injective (@binary N) :=
  (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective.comp Fin.val_injective

/-- The original specialization at powers of two. -/
abbrev power := At.power B binary

abbrev up := At.up (@binary N)

theorem power_step (b : Bool) (k : ℕ) :
    up (power B b k) = power B b (k+1) := At.power_step B binary b k

theorem coordinate (S : Space N) (b : Bool)
    (h : ∀ k, power B b k ∈ S) (j : Fin N) (hb : B b j) :
    Pi.basisFun ℚ (Fin N) j ∈ S :=
  At.coordinate B binary binary_injective S b h j hb

theorem covers (c : Fin N → Bool) (σ : Perm N)
    (pm : ∀ i, B (c i) (σ i)) :
    Covers (power B) (capacity c) :=
  At.covers B binary binary_injective c σ pm

end BipartiteRank.Layers.Plan
