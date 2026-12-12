import Mathlib

/-!
# Anchoring the energy of a table of collinear triples

This file works over any three alphabets. A corner and three labels
determine the whole cube. This encodes the energy as a subset of a product
of actual records with potential transfers, with no cleanup of coincidences.
-/

namespace OrchardRoots
open Finset
open scoped Classical
noncomputable section

structure LatinTable (X Y Z : Type) where
  A : Finset X
  B : Finset Y
  C : Finset Z
  T : Finset (X × Y × Z)
  sub : T ⊆ A ×ˢ (B ×ˢ C)
  xy : ∀ x y z z', (x,y,z) ∈ T → (x,y,z') ∈ T → z = z'
  xz : ∀ x y y' z, (x,y,z) ∈ T → (x,y',z) ∈ T → y = y'
  yz : ∀ x x' y z, (x,y,z) ∈ T → (x',y,z) ∈ T → x = x'

namespace LatinTable

variable {X Y Z : Type} (L : LatinTable X Y Z)
abbrev Record (X Y Z : Type) := X × Y × Z
abbrev Anchor (X Y : Type) := X × X × Y
abbrev Rows (X : Type) := (X × X) × (X × X)
abbrev Cols (Y : Type) := (Y × Y) × (Y × Y)

def link (x a : X) (y b : Y) : Prop :=
  ∃ z ∈ L.C, (x,y,z) ∈ L.T ∧ (a,b,z) ∈ L.T

def square (q : Rows X) (w : Y × Y) : Prop :=
  L.link q.1.1 q.1.2 w.1 w.2 ∧ L.link q.2.1 q.2.2 w.1 w.2

def rows : Finset (Rows X) := (L.A ×ˢ L.A) ×ˢ (L.A ×ˢ L.A)

def cubes : Finset (Rows X × Cols Y) :=
  (L.rows ×ˢ ((L.B ×ˢ L.B) ×ˢ (L.B ×ˢ L.B))).filter
    (fun w => L.square w.1 w.2.1 ∧ L.square w.1 w.2.2)

def anchors : Finset (Anchor X Y) := L.A ×ˢ (L.A ×ˢ L.B)

/-- An anchor fixes two opposite rows and the second column of the far face. -/
def jump (a : Anchor X Y) (x x' : X) : Prop :=
  ∃ d ∈ L.B, L.link x a.1 d a.2.2 ∧ L.link x' a.2.1 d a.2.2

def pass (a : Anchor X Y) (z z' : Z) : Prop :=
  ∃ b ∈ L.B, (a.1,b,z) ∈ L.T ∧ (a.2.1,b,z') ∈ L.T

def move (a : Anchor X Y) (t u : Record X Y Z) : Prop :=
  t ∈ L.T ∧ u ∈ L.T ∧ t.2.1 = u.2.1 ∧ L.jump a t.1 u.1 ∧ L.pass a t.2.2 u.2.2

def usable (a : Anchor X Y) (t : Record X Y Z) : Prop := ∃ u, L.move a t u

def dest (a : Anchor X Y) (t : Record X Y Z) :=
  if h : L.usable a t then Classical.choose h else t

lemma dest_spec {a : Anchor X Y} {t : Record X Y Z} (h : L.usable a t) :
    L.move a t (L.dest a t) := by
  rw [dest,dif_pos h]
  exact Classical.choose_spec h

lemma link_row {x a a' : X} {y b : Y}
    (u : L.link x a y b) (v : L.link x a' y b) : a = a' := by
  obtain ⟨z,_,h,h'⟩ := u
  obtain ⟨w,_,g,g'⟩ := v
  cases L.xy _ _ _ _ h g
  exact L.yz _ _ _ _ h' g'

lemma link_base {x x' a : X} {y b : Y}
    (u : L.link x a y b) (v : L.link x' a y b) : x = x' := by
  obtain ⟨z,_,h,h'⟩ := u
  obtain ⟨w,_,g,g'⟩ := v
  cases L.xy _ _ _ _ h' g'
  exact L.yz _ _ _ _ h g

lemma link_col {x a : X} {y y' b : Y}
    (u : L.link x a y b) (v : L.link x a y' b) : y = y' := by
  obtain ⟨z,_,h,h'⟩ := u
  obtain ⟨w,_,g,g'⟩ := v
  cases L.xy _ _ _ _ h' g'
  exact L.xz _ _ _ _ h g

lemma link_right {x a : X} {y b b' : Y}
    (u : L.link x a y b) (v : L.link x a y b') : b = b' := by
  obtain ⟨z,_,h,h'⟩ := u
  obtain ⟨w,_,g,g'⟩ := v
  cases L.xy _ _ _ _ h g
  exact L.xz _ _ _ _ h' g'

lemma jump_iff {a : Anchor X Y} {x x' v v' : X}
    (u : L.jump a x v) (w : L.jump a x' v') : v = v' ↔ x = x' := by
  obtain ⟨d,_,h,g⟩ := u
  obtain ⟨e,_,h',g'⟩ := w
  constructor
  · rintro rfl
    cases L.link_col g g'
    exact L.link_base h h'
  · rintro rfl
    cases L.link_col h h'
    exact L.link_base g g'

lemma pass_iff {a : Anchor X Y} {z z' v v' : Z}
    (u : L.pass a z v) (w : L.pass a z' v') : v = v' ↔ z = z' := by
  obtain ⟨d,_,h,g⟩ := u
  obtain ⟨e,_,h',g'⟩ := w
  constructor
  · rintro rfl
    cases L.xz _ _ _ _ g g'
    exact L.xy _ _ _ _ h h'
  · rintro rfl
    cases L.xz _ _ _ _ h h'
    exact L.xy _ _ _ _ g g'

lemma aligned {a : Anchor X Y} {t u : Record X Y Z} (ht : L.usable a t) (hu : L.usable a u) :
    ((L.dest a t).1 = (L.dest a u).1 ↔ t.1 = u.1) ∧
    ((L.dest a t).2.1 = (L.dest a u).2.1 ↔ t.2.1 = u.2.1) ∧
    ((L.dest a t).2.2 = (L.dest a u).2.2 ↔ t.2.2 = u.2.2) := by
  obtain ⟨_,_,h,j,k⟩ := L.dest_spec ht
  obtain ⟨_,_,h',j',k'⟩ := L.dest_spec hu
  exact ⟨L.jump_iff j j', by rw [h,h'], L.pass_iff k k'⟩

lemma jump_bound (x x' : X) :
    (L.anchors.filter (fun a => L.jump a x x')).card ≤ L.B.card^2 := by
  let F := L.anchors.filter (fun a => L.jump a x x')
  have ex (a) (h : a ∈ F) := (show L.jump a x x' from (mem_filter.mp h).2)
  have hin (a) (h : a ∈ F) : a.2.2 ∈ L.B :=
    (mem_product.mp (mem_product.mp (mem_filter.mp h).1).2).2
  let code (a) (h : a ∈ F) := (Classical.choose (ex a h),a.2.2)
  let set := F.attach.image (fun a => code a.1 a.2)
  have uniq : Set.InjOn (fun a : ↥F => code a.1 a.2) (↑F.attach) := by
    intro a _ b _ eq
    obtain ⟨d,e⟩ := Prod.mk.inj eq
    obtain ⟨_,ha,ka⟩ := Classical.choose_spec (ex a.1 a.2)
    obtain ⟨_,hb,kb⟩ := Classical.choose_spec (ex b.1 b.2)
    rw [d,e] at ha ka
    exact Subtype.ext (Prod.ext (L.link_row ha hb) (Prod.ext (L.link_row ka kb) e))
  have sub : set ⊆ L.B ×ˢ L.B := by
    intro c hc
    obtain ⟨a,_,rfl⟩ := mem_image.mp hc
    exact mem_product.mpr ⟨(Classical.choose_spec (ex a.1 a.2)).1,hin _ a.2⟩
  calc
    _ = F.attach.card := card_attach.symm
    _ = set.card := (card_image_of_injOn uniq).symm
    _ ≤ (L.B ×ˢ L.B).card := card_le_card sub
    _ = _ := by rw [card_product,sq]

lemma size : L.T.card ≤ L.A.card * L.B.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun t => (t.1,t.2.1))
  · intro t ht
    obtain ⟨h,h'⟩ := mem_product.mp (L.sub ht)
    exact mem_product.mpr ⟨h,(mem_product.mp h').1⟩
  · rintro ⟨x,y,z⟩ h ⟨a,b,c⟩ h' e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [L.xy _ _ _ _ h h']

def footprint (w : Rows X × Cols Y) : X × Y × Anchor X Y :=
  (w.1.1.1, w.2.1.1, w.1.1.2, w.1.2.2, w.2.2.2)

lemma footprint_injective : Set.InjOn (footprint (X := X) (Y := Y)) (L.cubes : Set (Rows X × Cols Y)) := by
  rintro ⟨⟨⟨x,a⟩,r,s⟩,⟨b,c⟩,d,e⟩ hu ⟨⟨⟨x',a'⟩,r',s'⟩,⟨b',c'⟩,d',e'⟩ hv h
  change (x,b,a,s,e) = (x',b',a',s',e') at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
  have p : L.link x a b c ∧ L.link r s b c := (mem_filter.mp hu).2.1
  have p' : L.link x a b c' ∧ L.link r' s b c' := (mem_filter.mp hv).2.1
  have q : L.link x a d e ∧ L.link r s d e := (mem_filter.mp hu).2.2
  have q' : L.link x a d' e ∧ L.link r' s d' e := (mem_filter.mp hv).2.2
  cases L.link_right p.1 p'.1
  cases L.link_base p.2 p'.2
  cases L.link_col q.1 q'.1
  rfl

lemma cubes_le_moves :
    L.cubes.card ≤ ∑ t ∈ L.T, (L.anchors.filter (fun a => L.usable a t)).card := by
  let S := (L.T ×ˢ L.anchors).filter (fun w => L.usable w.2 w.1)
  let label (w : Record X Y Z × Anchor X Y) := (w.1.1,w.1.2.1,w.2)
  have sub : L.cubes.image footprint ⊆ S.image label := by
    intro l hl
    obtain ⟨⟨⟨⟨x,a⟩,r,s⟩,⟨b,c⟩,d,e⟩,hw,rfl⟩ := mem_image.mp hl
    obtain ⟨hp,first,last⟩ := mem_filter.mp hw
    have hs : (x ∈ L.A ∧ a ∈ L.A) ∧ r ∈ L.A ∧ s ∈ L.A := by
      simpa only [rows,mem_product] using (mem_product.mp hp).1
    have ht : (b ∈ L.B ∧ c ∈ L.B) ∧ d ∈ L.B ∧ e ∈ L.B := by
      simpa only [mem_product] using (mem_product.mp hp).2
    obtain ⟨⟨z,_,hx,ha⟩,w,_,hr,hv⟩ :=
      (show L.link x a b c ∧ L.link r s b c from first)
    have hm : L.move (a,s,e) (x,b,z) (r,b,w) :=
      ⟨hx,hr,rfl,⟨d,ht.2.1,last⟩,⟨c,ht.1.2,ha,hv⟩⟩
    have anc : (a,s,e) ∈ L.anchors :=
      mem_product.mpr ⟨hs.1.2,mem_product.mpr ⟨hs.2.2,ht.2.2⟩⟩
    exact mem_image.mpr ⟨((x,b,z),(a,s,e)),
      mem_filter.mpr ⟨mem_product.mpr ⟨hx,anc⟩,(r,b,w),hm⟩,rfl⟩
  calc
    _ = (L.cubes.image footprint).card := (card_image_of_injOn L.footprint_injective).symm
    _ ≤ (S.image label).card := card_le_card sub
    _ ≤ S.card := card_image_le
    _ = _ := by
      simp only [S,Finset.card_filter,sum_product]

def witnesses (q : Rows X) : Finset (Y × Y) :=
  (L.B ×ˢ L.B).filter (L.square q)

lemma cubes_eq_sum : L.cubes.card = ∑ q ∈ L.rows, (L.witnesses q).card ^ 2 := by
  calc
    _ = ∑ q ∈ L.rows,
        (((L.B ×ˢ L.B) ×ˢ (L.B ×ˢ L.B)).filter
          (fun w => L.square q w.1 ∧ L.square q w.2)).card := by
      rw [cubes,Finset.card_filter,sum_product]
      exact sum_congr rfl fun q _ => (Finset.card_filter ..).symm
    _ = _ := by simp_rw [filter_product,card_product,sq,witnesses]

/-- The off-diagonal energy from the public Green R5 statement.
The auxiliary column and row distinctness restrictions only decrease the count. -/
def transitions (b c : Y) : Finset (X × X) :=
  (L.A ×ˢ L.A).filter (fun a => a.1 ≠ a.2 ∧ L.link a.1 a.2 b c)

def weight (q : Rows X) : ℕ :=
  ((L.B ×ˢ L.B).filter (fun b => b.1 ≠ b.2 ∧
      q.1 ∈ L.transitions b.1 b.2 ∧ q.2 ∈ L.transitions b.1 b.2)).card

def energy : ℕ :=
  ∑ q ∈ L.rows.filter (fun q => q.1 ≠ q.2 ∧ 0 < L.weight q), L.weight q * (L.weight q - 1)

theorem energy_le_moves :
    L.energy ≤ ∑ t ∈ L.T, (L.anchors.filter (fun a => L.usable a t)).card := by
  apply le_trans _ L.cubes_le_moves
  rw [L.cubes_eq_sum]
  have h (q : Rows X) : L.weight q ≤ (L.witnesses q).card := by
    apply card_le_card
    intro b hb
    obtain ⟨hm,_,h₁,h₂⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hm,(mem_filter.mp h₁).2.2,(mem_filter.mp h₂).2.2⟩
  unfold energy
  refine (sum_le_sum_of_subset (filter_subset _ _)).trans (sum_le_sum fun q _ => ?_)
  rw [sq]
  exact Nat.mul_le_mul (h q) ((Nat.sub_le _ _).trans (h q))

#print axioms energy_le_moves
#print axioms jump_bound
#print axioms aligned
end LatinTable
end
end OrchardRoots
