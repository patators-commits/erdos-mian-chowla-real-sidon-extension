module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic

@[expose] public section

open scoped Classical

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def IsSidonReal (S : Finset ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

namespace Stage3Shunt

noncomputable def cubeShunt (S : Finset ℝ) : Finset ℝ :=
  S.biUnion fun a => S.biUnion fun b => S.image fun c => a + b - c

noncomputable def midpoints (S : Finset ℝ) : Finset ℝ :=
  S.biUnion fun a => (S.filter fun b => a < b).image fun b => (a + b) / 2

noncomputable def jBar (S : Finset ℝ) : Finset ℝ :=
  cubeShunt S ∪ midpoints S

noncomputable def gridSet (N : ℕ) : Finset ℝ :=
  (Finset.Icc 1 N).image (Nat.cast : ℕ → ℝ)

noncomputable def gridInterior (N : ℕ) : Finset ℝ :=
  (Finset.Icc 2 (N - 1)).image (Nat.cast : ℕ → ℝ)

noncomputable def refPoly (N : ℕ) (x : ℝ) : ℝ :=
  (gridInterior N).prod fun j => x - j

noncomputable def intPoly (N : ℕ) (A : Finset ℝ) (x : ℝ) : ℝ :=
  (A \ {(1 : ℝ), (N : ℝ)}).prod fun a => x - a

noncomputable def contactOp (N : ℕ) (A : Finset ℝ) (x : ℝ) : ℝ :=
  refPoly N x - intPoly N A x

noncomputable def contactH0 (N : ℕ) (A : Finset ℝ) : ℝ :=
  contactOp N A 0

def InFullBlindFiber (N : ℕ) (A : Finset ℝ) : Prop :=
  (1 : ℝ) ∈ A ∧ (N : ℝ) ∈ A ∧ A.card = N ∧
    ∀ x : ℝ, contactOp N A x = contactH0 N A

structure SidonCubeMidpointCosetAnchor (A : Finset ℝ) (G : Type)
    [AddCommGroup G] where
  φ : ℝ → G
  map_add_eq : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → φ a + φ b = φ c + φ d
  ker_sidon : IsSidonReal (A.filter fun x => φ x = 0)
  inj_nonker : ∀ a ∈ A, ∀ b ∈ A, φ a ≠ 0 → φ b ≠ 0 → φ a = φ b → a = b
  sum_ne_zero : ∀ a ∈ A, ∀ b ∈ A, φ a ≠ 0 → φ b ≠ 0 → φ a + φ b ≠ 0
  sum_ne_single : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
    φ a ≠ 0 → φ b ≠ 0 → φ c ≠ 0 → φ a + φ b ≠ φ c
  sidon_nonker : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    φ a ≠ 0 → φ b ≠ 0 → φ c ≠ 0 → φ d ≠ 0 →
    φ a + φ b = φ c + φ d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

end Stage3Shunt

theorem erdos_340_mian_chowla_forward_extension (S : Finset ℝ) (x : ℝ)
    (hS : IsSidonReal S) (hx : ∀ s ∈ S, s < x) :
    IsSidonReal (insert x S) ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, c < a → a ≤ b → x ≠ a + b - c := by
  sorry

theorem erdos_340_mian_chowla_prefix_diff33 :
    let S := ({1,2,4,8,13,21,31,45} : Finset ℕ).image (Nat.cast : ℕ → ℝ);
    IsSidonReal S ∧ S.card = 8 ∧
    (∀ m : ℕ, m ∈ Finset.Icc 1 45 → (m : ℝ) ∉ S →
      ¬ IsSidonReal (insert (m : ℝ) (S.filter fun s => s < (m : ℝ)))) ∧
    (∀ a ∈ S, ∀ b ∈ S, a - b ≠ (33 : ℝ)) := by
  sorry
