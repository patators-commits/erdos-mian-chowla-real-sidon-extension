module

public import ErdosMianChowlaRealSidonExtension.Defs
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

namespace Stage3Shunt

noncomputable def pairs (S : Finset ℝ) : Finset (ℝ × ℝ) :=
  (S ×ˢ S).filter fun p => p.1 < p.2

lemma pair_count (S : Finset ℝ) :
    2 * (pairs S).card + S.card = S.card * S.card := by
  let P := pairs S
  let R := P.image Prod.swap
  let D := S.image fun a => (a,a)
  have pm (a b : ℝ) : (a,b) ∈ P ↔ (a ∈ S ∧ b ∈ S) ∧ a < b := by
    simp [P, pairs]
  have rm (a b : ℝ) : (a,b) ∈ R ↔ (b,a) ∈ P := by
    constructor
    · intro h
      obtain ⟨p,hp,e⟩ := Finset.mem_image.mp h
      have ep : p = (b,a) := congrArg Prod.swap e
      exact ep ▸ hp
    · intro h
      exact Finset.mem_image.mpr ⟨(b,a),h,rfl⟩
  have dr : Disjoint P R := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ ha hb
    exact (not_lt_of_ge ((pm a b).mp ha).2.le)
      ((pm b a).mp ((rm a b).mp hb)).2
  have dd : Disjoint (P ∪ R) D := by
    apply Finset.disjoint_left.mpr
    intro p hp hd
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hd
    rcases Finset.mem_union.mp hp with h | h
    · exact lt_irrefl a ((pm a a).mp h).2
    · exact lt_irrefl a ((pm a a).mp ((rm a a).mp h)).2
  have part : (P ∪ R) ∪ D = S ×ˢ S := by
    ext ⟨a,b⟩
    rw [Finset.mem_union, Finset.mem_union, rm, pm, pm, Finset.mem_product]
    constructor
    · rintro ((h | h) | h)
      · exact h.1
      · exact ⟨h.1.2,h.1.1⟩
      · obtain ⟨x,hx,e⟩ := Finset.mem_image.mp h
        have ea : x = a := congrArg Prod.fst e
        have eb : x = b := congrArg Prod.snd e
        exact ⟨ea ▸ hx,eb ▸ hx⟩
    · rintro ⟨ha,hb⟩
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inl ⟨⟨ha,hb⟩,h⟩)
      · subst b
        exact Or.inr (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
      · exact Or.inl (Or.inr ⟨⟨hb,ha⟩,h⟩)
  have cr : R.card = P.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.swap h)
  have cd : D.card = S.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have he := congrArg Finset.card part
  rw [Finset.card_union_of_disjoint dd, Finset.card_union_of_disjoint dr,
    cr, cd, Finset.card_product] at he
  change 2 * P.card + S.card = S.card * S.card
  omega

lemma envelope_count (S : Finset ℝ) :
    2 * (jBar S).card ≤ S.card ^ 3 + S.card := by
  let P := pairs S
  let M := P.image fun p => (p.1 + p.2) / 2
  let f : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    if q.2 = q.1.1 then q.1.1 + q.1.1 - q.1.2
    else if q.2 = q.1.2 then q.1.2 + q.1.2 - q.1.1
    else q.1.1 + q.1.2 - q.2
  let U := (P ×ˢ S).image f
  have pm (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) (h : a < b) :
      (a,b) ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,h⟩
  have hit (a b c : ℝ) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (h : a < b) : f ((a,b),c) ∈ U :=
    Finset.mem_image.mpr ⟨((a,b),c),
      Finset.mem_product.mpr ⟨pm a b ha hb h,hc⟩,rfl⟩
  have cover : jBar S ⊆ (S ∪ M) ∪ U := by
    intro x hx
    simp only [jBar, cubeShunt, midpoints, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hx
    rw [Finset.mem_union, Finset.mem_union]
    rcases hx with ⟨a,ha,b,hb,c,hc,rfl⟩ | ⟨a,ha,b,⟨hb,h⟩,rfl⟩
    · by_cases hca : c = a
      · subst c
        left
        left
        simpa using hb
      by_cases hcb : c = b
      · subst c
        left
        left
        simpa using ha
      right
      rcases lt_trichotomy a b with h | h | h
      · simpa [f,hca,hcb] using hit a b c ha hb hc h
      · subst b
        rcases lt_or_gt_of_ne hca with h | h
        · simpa [f,h.ne',h.ne] using hit c a a hc ha ha h
        · simpa [f] using hit a c a ha hc ha h
      · simpa [f,hca,hcb,add_comm] using hit b a c hb ha hc h
    · exact Or.inl (Or.inr (Finset.mem_image.mpr
        ⟨(a,b),pm a b ha hb h,rfl⟩))
  have cm : M.card ≤ P.card := Finset.card_image_le
  have cu : U.card ≤ P.card * S.card := by
    have h : U.card ≤ (P ×ˢ S).card := Finset.card_image_le
    simpa only [Finset.card_product] using h
  have bound : (jBar S).card ≤ S.card + P.card + P.card * S.card := by
    have h₁ := Finset.card_le_card cover
    have h₂ := Finset.card_union_le (S ∪ M) U
    have h₃ := Finset.card_union_le S M
    omega
  have hp : 2 * P.card + S.card = S.card * S.card := pair_count S
  have hq := congrArg (fun t : ℕ => t * S.card) hp
  change (2 * P.card + S.card) * S.card =
    S.card * S.card * S.card at hq
  nlinarith only [bound,hp,hq]

lemma shunt_jBar_factoring (S : Finset ℝ) (hS : IsSidonReal S) :
    S ⊆ jBar S ∧
    (∀ x : ℝ, x ∉ S → (IsSidonReal (insert x S) ↔ x ∉ jBar S)) ∧
    2 * (jBar S).card ≤ S.card ^ 3 + S.card ∧
    (∀ x : ℝ, (∀ s ∈ S, s < x) →
      (x ∉ jBar S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
        c < a → a ≤ b → x ≠ a + b - c)) := by
  have spec (x : ℝ) : x ∈ jBar S ↔
      (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b - c = x) ∨
      (∃ a ∈ S, ∃ b, (b ∈ S ∧ a < b) ∧ (a + b) / 2 = x) := by
    simp only [jBar,cubeShunt,midpoints,Finset.mem_union,
      Finset.mem_biUnion,Finset.mem_image,Finset.mem_filter]
  refine ⟨?_,?_,envelope_count S,?_⟩
  · intro x hx
    exact (spec x).mpr (Or.inl ⟨x,hx,x,hx,x,hx,by ring⟩)
  · intro x hx
    have hi : x ∈ insert x S := Finset.mem_insert_self _ _
    have old (a : ℝ) (ha : a ∈ S) : a ∈ insert x S :=
      Finset.mem_insert_of_mem ha
    constructor
    · intro hs hj
      rcases (spec x).mp hj with
        ⟨a,ha,b,hb,c,hc,e⟩ | ⟨a,ha,b,⟨hb,_⟩,e⟩
      · rcases hs x hi c (old c hc) a (old a ha) b (old b hb)
          (by linarith) with h | h
        · exact hx (h.1.symm ▸ ha)
        · exact hx (h.1.symm ▸ hb)
      · rcases hs x hi x hi a (old a ha) b (old b hb)
          (by linarith) with h | h
        · exact hx (h.1.symm ▸ ha)
        · exact hx (h.1.symm ▸ hb)
    · intro out
      have one (a b c : ℝ) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
          x + c ≠ a + b := by
        intro e
        exact out ((spec x).mpr (Or.inl ⟨a,ha,b,hb,c,hc,by linarith⟩))
      have two (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) : x + x ≠ a + b := by
        intro e
        rcases lt_trichotomy a b with h | h | h
        · exact out ((spec x).mpr (Or.inr ⟨a,ha,b,⟨hb,h⟩,by linarith⟩))
        · have ex : x = a := by linarith
          exact hx (ex.symm ▸ ha)
        · exact out ((spec x).mpr (Or.inr ⟨b,hb,a,⟨ha,h⟩,by linarith⟩))
      intro a ha b hb c hc d hd e
      simp only [Finset.mem_insert] at ha hb hc hd
      rcases ha with rfl | ha <;> rcases hb with rfl | hb <;>
        rcases hc with rfl | hc <;> rcases hd with rfl | hd
      · left; exact ⟨rfl,rfl⟩
      · left; constructor <;> linarith
      · left; constructor <;> linarith
      · exact (two c d hc hd e).elim
      · left; constructor <;> linarith
      · left; constructor <;> linarith
      · right; constructor <;> linarith
      · exact (one c d b hc hd hb e).elim
      · left; constructor <;> linarith
      · right; constructor <;> linarith
      · left; constructor <;> linarith
      · exact (one c d a hc hd ha (by linarith)).elim
      · exact (two a b ha hb e.symm).elim
      · exact (one a b d ha hb hd e.symm).elim
      · exact (one a b c ha hb hc (by linarith)).elim
      · exact hS a ha b hb c hc d hd e
  · intro x hx
    constructor
    · intro out a ha b hb c hc _ _ e
      exact out ((spec x).mpr (Or.inl ⟨a,ha,b,hb,c,hc,e.symm⟩))
    · intro ok hj
      rcases (spec x).mp hj with
        ⟨a,ha,b,hb,c,hc,e⟩ | ⟨a,ha,b,⟨hb,_⟩,e⟩
      · rcases le_total a b with h | h
        · exact ok a ha b hb c hc (by linarith [hx b hb]) h e.symm
        · exact ok b hb a ha c hc (by linarith [hx a ha]) h (by linarith)
      · linarith [hx a ha,hx b hb]

lemma castInj : Function.Injective (Nat.cast : ℕ → ℝ) := by
  intro a b e
  exact_mod_cast e

lemma grid_card (N : ℕ) : (gridSet N).card = N := by
  rw [gridSet, Finset.card_image_of_injective _ castInj, Nat.card_Icc]
  omega

lemma blind_fiber_contact_patch (N : ℕ) (A : Finset ℝ) :
    (2 ≤ N → (InFullBlindFiber N A ∧ contactH0 N A = 0 ↔ A = gridSet N)) ∧
    (3 ≤ N → N % 2 = 1 → InFullBlindFiber N A → contactH0 N A ≠ 0 →
      ((1 : ℝ) + (N : ℝ)) / 2 ∉ A) := by
  have cut : gridSet N \ {(1 : ℝ),(N : ℝ)} = gridInterior N := by
    ext x
    constructor
    · intro hx
      obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
      have h1 : j ≠ 1 := by
        intro e
        subst j
        exact hn (by simp)
      have h2 : j ≠ N := by
        intro e
        subst j
        exact hn (by simp)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩
    · intro hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
        ⟨j,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩,?_⟩
      intro h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with h | h
      · have : j = 1 := by exact_mod_cast h
        omega
      · have : j = N := castInj h
        omega
  have roots (T : Finset ℝ) (x : ℝ) :
      (T.prod fun a => x - a) = 0 ↔ x ∈ T := by
    rw [Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨a,ha,e⟩
      exact (sub_eq_zero.mp e).symm ▸ ha
    · intro h
      exact ⟨x,h,sub_self _⟩
  constructor
  · intro hN
    constructor
    · rintro ⟨⟨h1,hN',hc,hf⟩,hz⟩
      apply Finset.eq_of_subset_of_card_le _ (by rw [grid_card,hc])
      intro x hx
      by_cases he : x ∈ ({(1 : ℝ),(N : ℝ)} : Finset ℝ)
      · simp only [Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_image.mpr ⟨1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
            by simp⟩
        · exact Finset.mem_image.mpr ⟨N,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩
      have hi : intPoly N A x = 0 :=
        (roots _ x).mpr (Finset.mem_sdiff.mpr ⟨hx,he⟩)
      have hr : refPoly N x = 0 := by
        have hh := hf x
        rw [contactOp,hi,hz,sub_zero] at hh
        exact hh
      have hm : x ∈ gridInterior N := (roots _ x).mp hr
      rw [← cut] at hm
      exact (Finset.mem_sdiff.mp hm).1
    · intro e
      subst A
      have zero (x : ℝ) : contactOp N (gridSet N) x = 0 := by
        simp only [contactOp,refPoly,intPoly,cut,sub_self]
      exact ⟨⟨Finset.mem_image.mpr ⟨1,Finset.mem_Icc.mpr
        ⟨by omega,by omega⟩,by simp⟩,
        Finset.mem_image.mpr ⟨N,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩,
        grid_card N,fun x => (zero x).trans (zero 0).symm⟩,zero 0⟩
  · intro hN ho hf hn hm
    let j := (N + 1) / 2
    have hj : 2 * j = 1 + N := by dsimp [j]; omega
    have hj' : (2 : ℝ) * (j : ℝ) = 1 + (N : ℝ) := by exact_mod_cast hj
    have he : (j : ℝ) = (1 + (N : ℝ)) / 2 := by linarith
    have hg : (1 + (N : ℝ)) / 2 ∈ gridInterior N :=
      Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,he⟩
    have hr : refPoly N ((1 + (N : ℝ)) / 2) = 0 := (roots _ _).mpr hg
    rw [← cut] at hg
    have hi : intPoly N A ((1 + (N : ℝ)) / 2) = 0 :=
      (roots _ _).mpr (Finset.mem_sdiff.mpr ⟨hm,(Finset.mem_sdiff.mp hg).2⟩)
    apply hn
    rw [← hf.2.2.2 ((1 + (N : ℝ)) / 2),contactOp,hr,hi,sub_zero]

lemma grid_difference_upper_bound (N : ℕ) (S : Finset ℝ)
    (hSub : S ⊆ gridSet N) (hS : IsSidonReal S) :
    S.card * (S.card - 1) ≤ 2 * (N - 1) := by
  let f : ℝ × ℝ → ℝ := fun p => p.2 - p.1
  have inj : Set.InjOn f ↑(pairs S) := by
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hq e
    obtain ⟨hab,hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hcd,hr⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
    change b - a = d - c at e
    change a < b at hl
    rcases hS b hb c hc d hd a ha (by linarith) with h | h
    · exact Prod.ext h.2.symm h.1
    · exact (hl.ne h.1.symm).elim
  have sub : (pairs S).image f ⊆ gridSet (N - 1) := by
    intro x hx
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hab,hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    change a < b at hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hSub ha)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (hSub hb)
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
    have h : i < j := by exact_mod_cast hl
    exact Finset.mem_image.mpr ⟨j-i,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      Nat.cast_sub h.le⟩
  have b := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,grid_card] at b
  have p := pair_count S
  rw [Nat.mul_sub,Nat.mul_one]
  omega

def marks : Finset ℕ := {1,2,4,8,13,21,31,45}

lemma certificate :
    (∀ a ∈ marks, ∀ b ∈ marks, ∀ c ∈ marks, ∀ d ∈ marks,
      a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)) ∧
    marks.card = 8 ∧
    (∀ m ∈ Finset.Icc 1 45, m ∉ marks →
      ∃ a ∈ marks, ∃ b ∈ marks, ∃ c ∈ marks,
        a < m ∧ b < m ∧ c < m ∧ m+c=a+b) ∧
    (∀ a ∈ marks, ∀ b ∈ marks, a ≠ 33+b) := by
  decide +kernel

lemma coset_anchor_and_mian_chowla_witness :
    (∀ (A : Finset ℝ) (G : Type) [AddCommGroup G],
      Nonempty (SidonCubeMidpointCosetAnchor A G) → IsSidonReal A) ∧
    (∀ N : ℕ, 2 ≤ N → ∃ A : Finset ℝ,
      (1 : ℝ) ∈ A ∧ (N : ℝ) ∈ A ∧ (∀ x ∈ A, (1 : ℝ) ≤ x ∧ x ≤ (N : ℝ)) ∧
      A.card = N ∧ Nonempty (SidonCubeMidpointCosetAnchor A ℝ)) ∧
    (let S := ({1,2,4,8,13,21,31,45} : Finset ℕ).image (Nat.cast : ℕ → ℝ);
     IsSidonReal S ∧ S.card = 8 ∧
     (∀ m : ℕ, m ∈ Finset.Icc 1 45 → (m : ℝ) ∉ S →
       ¬ IsSidonReal (insert (m : ℝ) (S.filter fun s => s < (m : ℝ)))) ∧
     (∀ a ∈ S, ∀ b ∈ S, a - b ≠ (33 : ℝ))) := by
  refine ⟨?_,?_,?_⟩
  · intro A G inst hw
    obtain ⟨w⟩ := hw
    intro a ha b hb c hc d hd e
    have f := w.map_add_eq a ha b hb c hc d hd e
    by_cases za : w.φ a = 0 <;> by_cases zb : w.φ b = 0 <;>
      by_cases zc : w.φ c = 0 <;> by_cases zd : w.φ d = 0
    all_goals try rewrite [za] at f
    all_goals try rewrite [zb] at f
    all_goals try rewrite [zc] at f
    all_goals try rewrite [zd] at f
    all_goals repeat' first | rewrite [zero_add] at f | rewrite [add_zero] at f
    · exact w.ker_sidon a (Finset.mem_filter.mpr ⟨ha,za⟩)
        b (Finset.mem_filter.mpr ⟨hb,zb⟩) c (Finset.mem_filter.mpr ⟨hc,zc⟩)
        d (Finset.mem_filter.mpr ⟨hd,zd⟩) e
    · exact (zd f.symm).elim
    · exact (zc f.symm).elim
    · exact (w.sum_ne_zero c hc d hd zc zd f.symm).elim
    · exact (zb f).elim
    · have h := w.inj_nonker b hb d hd zb zd f
      exact Or.inl ⟨by linarith,h⟩
    · have h := w.inj_nonker b hb c hc zb zc f
      exact Or.inr ⟨by linarith,h⟩
    · exact (w.sum_ne_single c hc d hd b hb zc zd zb f.symm).elim
    · exact (za f).elim
    · have h := w.inj_nonker a ha d hd za zd f
      exact Or.inr ⟨h,by linarith⟩
    · have h := w.inj_nonker a ha c hc za zc f
      exact Or.inl ⟨h,by linarith⟩
    · exact (w.sum_ne_single c hc d hd a ha zc zd za f.symm).elim
    · exact (w.sum_ne_zero a ha b hb za zb f).elim
    · exact (w.sum_ne_single a ha b hb d hd za zb zd f).elim
    · exact (w.sum_ne_single a ha b hb c hc za zb zc f).elim
    · exact w.sidon_nonker a ha b hb c hc d hd za zb zc zd f
  · intro N hN
    have hn : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have avoid (T : Finset ℝ) : ∀ a b : ℝ, a < b →
        ∃ x : ℝ, a < x ∧ x < b ∧ x ∉ T := by
      induction T using Finset.induction_on with
      | empty =>
        intro a b h
        exact ⟨(a+b)/2,by linarith,by linarith,by simp⟩
      | @insert y T _ ih =>
        intro a b h
        obtain ⟨x,ax,xb,hx⟩ := ih a b h
        by_cases e : x = y
        · subst y
          obtain ⟨z,az,zx,hz⟩ := ih a x ax
          exact ⟨z,az,zx.trans xb,by simp [zx.ne,hz]⟩
        · exact ⟨x,ax,xb,by simp [e,hx]⟩
    have build (k : ℕ) : ∃ A : Finset ℝ, (1 : ℝ) ∈ A ∧ (N : ℝ) ∈ A ∧
        (∀ x ∈ A, 1 ≤ x ∧ x ≤ (N : ℝ)) ∧ A.card = k+2 ∧ IsSidonReal A := by
      induction k with
      | zero =>
        refine ⟨{1,(N : ℝ)},by simp,by simp,?_,?_,?_⟩
        · intro x hx
          simp only [Finset.mem_insert,Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact ⟨by linarith,by linarith⟩
        · rw [Finset.card_insert_of_notMem (by simp [hn.ne]),Finset.card_singleton]
        · intro a ha b hb c hc d hd e
          simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc hd
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
            first | (left; constructor <;> linarith) | (right; constructor <;> linarith)
      | succ k ih =>
        obtain ⟨A,h1,h2,hb,hc,hs⟩ := ih
        obtain ⟨x,hx,hy,hj⟩ := avoid (jBar A) 1 N hn
        have hf := shunt_jBar_factoring A hs
        have ho : x ∉ A := fun h => hj (hf.1 h)
        refine ⟨insert x A,Finset.mem_insert_of_mem h1,
          Finset.mem_insert_of_mem h2,?_,?_,(hf.2.1 x ho).mpr hj⟩
        · intro y hy'
          rcases Finset.mem_insert.mp hy' with rfl | h
          · exact ⟨hx.le,hy.le⟩
          · exact hb y h
        · rw [Finset.card_insert_of_notMem ho,hc]
    obtain ⟨A,h1,h2,hb,hc,hs⟩ := build (N-2)
    refine ⟨A,h1,h2,hb,by omega,⟨⟨fun x => x + (N : ℝ),?_,?_,?_,?_,?_,?_⟩⟩⟩
    · intro a _ b _ c _ d _ e
      change a + (N : ℝ) + (b + (N : ℝ)) =
        c + (N : ℝ) + (d + (N : ℝ))
      linarith
    · intro a ha
      obtain ⟨ha,e⟩ := Finset.mem_filter.mp ha
      change a + (N : ℝ) = 0 at e
      exfalso
      linarith [(hb a ha).1]
    · intro a _ b _ _ _ e
      change a + (N : ℝ) = b + (N : ℝ) at e
      linarith
    · intro a ha b hb' _ _ e
      change a + (N : ℝ) + (b + (N : ℝ)) = 0 at e
      linarith [(hb a ha).1,(hb b hb').1]
    · intro a ha b hb' c hc' _ _ _ e
      change a + (N : ℝ) + (b + (N : ℝ)) = c + (N : ℝ) at e
      linarith [(hb a ha).1,(hb b hb').1,(hb c hc').2]
    · intro a ha b hb' c hc' d hd _ _ _ _ e
      change a + (N : ℝ) + (b + (N : ℝ)) =
        c + (N : ℝ) + (d + (N : ℝ)) at e
      exact hs a ha b hb' c hc' d hd (by linarith)
  · let S := marks.image (Nat.cast : ℕ → ℝ)
    change IsSidonReal S ∧ S.card = 8 ∧
      (∀ m : ℕ, m ∈ Finset.Icc 1 45 → (m : ℝ) ∉ S →
        ¬ IsSidonReal (insert (m : ℝ) (S.filter fun s => s < (m : ℝ)))) ∧
      (∀ a ∈ S, ∀ b ∈ S, a - b ≠ (33 : ℝ))
    refine ⟨?_,?_,?_,?_⟩
    · intro a ha b hb c hc d hd e
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hd
      have ee : i+j=k+l := by exact_mod_cast e
      rcases certificate.1 i hi j hj k hk l hl ee with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    · exact (Finset.card_image_of_injective _ castInj).trans certificate.2.1
    · intro m hm ho hs
      have hm' : m ∉ marks := fun h => ho (Finset.mem_image.mpr ⟨m,h,rfl⟩)
      obtain ⟨a,ha,b,hb,c,hc,la,lb,lc,e⟩ := certificate.2.2.1 m hm hm'
      let T := insert (m : ℝ) (S.filter fun s => s < (m : ℝ))
      have mem (u : ℕ) (hu : u ∈ marks) (lu : u < m) : (u : ℝ) ∈ T :=
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨u,hu,rfl⟩,by exact_mod_cast lu⟩)
      have ea : (a : ℝ) < m := by exact_mod_cast la
      have eb : (b : ℝ) < m := by exact_mod_cast lb
      rcases hs m (Finset.mem_insert_self _ _) c (mem c hc lc)
          a (mem a ha la) b (mem b hb lb) (by exact_mod_cast e) with h | h
      · exact ea.ne h.1.symm
      · exact eb.ne h.1.symm
    · intro a ha b hb e
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
      have ee : (i : ℝ) = 33 + (j : ℝ) := by linarith
      exact certificate.2.2.2 i hi j hj (by exact_mod_cast ee)

end Stage3Shunt

theorem erdos_530_sidon_greedy_extension (A S : Finset ℝ)
    (hSub : S ⊆ A) (hS : IsSidonReal S)
    (hCard : S.card ^ 3 + S.card < 2 * A.card) :
    ∃ x ∈ A, x ∉ S ∧ IsSidonReal (insert x S) := by
  have _ := hSub
  have hf := Stage3Shunt.shunt_jBar_factoring S hS
  have hn : ¬ A ⊆ Stage3Shunt.jBar S := by
    intro h
    have := Finset.card_le_card h
    have := hf.2.2.1
    omega
  by_contra h
  apply hn
  intro x hx
  by_contra hj
  have ho : x ∉ S := fun hs => hj (hf.1 hs)
  exact h ⟨x,hx,ho,(hf.2.1 x ho).mpr hj⟩

theorem erdos_530_universal_sidon_lower_bound (A : Finset ℝ) :
    ∃ S, S ⊆ A ∧ IsSidonReal S ∧ 2 * A.card ≤ S.card ^ 3 + S.card := by
  have go (k : ℕ) : ∀ S : Finset ℝ, S ⊆ A → IsSidonReal S →
      A.card - S.card ≤ k →
      ∃ T, T ⊆ A ∧ IsSidonReal T ∧ 2 * A.card ≤ T.card ^ 3 + T.card := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hsub hs hr
      by_cases h : 2 * A.card ≤ S.card ^ 3 + S.card
      · exact ⟨S,hsub,hs,h⟩
      obtain ⟨x,hx,ho,hi⟩ :=
        erdos_530_sidon_greedy_extension A S hsub hs (by omega)
      have sub := Finset.insert_subset_iff.mpr ⟨hx,hsub⟩
      have hc := Finset.card_insert_of_notMem ho
      have hl := Finset.card_le_card sub
      exact ih (A.card - (insert x S).card) (by omega)
        (insert x S) sub hi le_rfl
  exact go A.card ∅ (Finset.empty_subset A) (by intro a ha; simp at ha) (by omega)

theorem erdos_530_grid_sidon_upper_bound (N : ℕ) (S : Finset ℝ)
    (hSub : S ⊆ (Finset.Icc 1 N).image (Nat.cast : ℕ → ℝ))
    (hS : IsSidonReal S) :
    S.card * (S.card - 1) ≤ 2 * (N - 1) :=
  Stage3Shunt.grid_difference_upper_bound N S hSub hS

theorem erdos_530_real_interval_full_sidon (N : ℕ) (hN : 2 ≤ N) :
    ∃ A : Finset ℝ, (1 : ℝ) ∈ A ∧ (N : ℝ) ∈ A ∧
      (∀ x ∈ A, (1 : ℝ) ≤ x ∧ x ≤ (N : ℝ)) ∧
      A.card = N ∧ IsSidonReal A := by
  have w := Stage3Shunt.coset_anchor_and_mian_chowla_witness
  obtain ⟨A,h1,h2,hb,hc,hw⟩ := w.2.1 N hN
  exact ⟨A,h1,h2,hb,hc,w.1 A ℝ hw⟩

theorem erdos_530_full_blind_fiber_dichotomy (N : ℕ) (A : Finset ℝ)
    (h1 : (1 : ℝ) ∈ A) (hN_mem : (N : ℝ) ∈ A) (hCard : A.card = N)
    (hConst : ∀ x : ℝ,
      ((Finset.Icc 2 (N - 1)).image (Nat.cast : ℕ → ℝ)).prod (fun j => x - j) -
        (A \ {(1 : ℝ), (N : ℝ)}).prod (fun a => x - a) =
      ((Finset.Icc 2 (N - 1)).image (Nat.cast : ℕ → ℝ)).prod (fun j => 0 - j) -
        (A \ {(1 : ℝ), (N : ℝ)}).prod (fun a => 0 - a)) :
    (2 ≤ N →
      ((Finset.Icc 2 (N - 1)).image (Nat.cast : ℕ → ℝ)).prod (fun j => 0 - j) -
        (A \ {(1 : ℝ), (N : ℝ)}).prod (fun a => 0 - a) = 0 →
      ∀ S : Finset ℝ, S ⊆ A → IsSidonReal S →
        S.card * (S.card - 1) ≤ 2 * (N - 1)) ∧
    (3 ≤ N → N % 2 = 1 →
      ((Finset.Icc 2 (N - 1)).image (Nat.cast : ℕ → ℝ)).prod (fun j => 0 - j) -
        (A \ {(1 : ℝ), (N : ℝ)}).prod (fun a => 0 - a) ≠ 0 →
      ((1 : ℝ) + (N : ℝ)) / 2 ∉ A) := by
  have hf : Stage3Shunt.InFullBlindFiber N A := ⟨h1,hN_mem,hCard,hConst⟩
  have hp := Stage3Shunt.blind_fiber_contact_patch N A
  refine ⟨fun h2 hz S hsub hs => ?_,fun h3 ho hn => hp.2 h3 ho hf hn⟩
  have e := (hp.1 h2).mp ⟨hf,hz⟩
  rw [e] at hsub
  exact Stage3Shunt.grid_difference_upper_bound N S hsub hs

theorem erdos_340_mian_chowla_forward_extension (S : Finset ℝ) (x : ℝ)
    (hS : IsSidonReal S) (hx : ∀ s ∈ S, s < x) :
    IsSidonReal (insert x S) ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, c < a → a ≤ b → x ≠ a + b - c := by
  have hf := Stage3Shunt.shunt_jBar_factoring S hS
  have ho : x ∉ S := fun h => (hx x h).ne rfl
  exact (hf.2.1 x ho).trans (hf.2.2.2 x hx)

theorem erdos_340_mian_chowla_prefix_diff33 :
    let S := ({1,2,4,8,13,21,31,45} : Finset ℕ).image (Nat.cast : ℕ → ℝ);
    IsSidonReal S ∧ S.card = 8 ∧
    (∀ m : ℕ, m ∈ Finset.Icc 1 45 → (m : ℝ) ∉ S →
      ¬ IsSidonReal (insert (m : ℝ) (S.filter fun s => s < (m : ℝ)))) ∧
    (∀ a ∈ S, ∀ b ∈ S, a - b ≠ (33 : ℝ)) :=
  Stage3Shunt.coset_anchor_and_mian_chowla_witness.2.2
