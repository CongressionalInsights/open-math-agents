import Green
import Cube
import Transfer

/-!
# Reading aligned triples as distinct original geometric lines

A base triple and all its transfers are put through a common packing,
so a single choice of three marked points per line works for all slots.
-/
namespace OrchardRoots.Energy
open Finset Green69 LatinTable
open scoped Classical
noncomputable section

abbrev Pt := ℝ × ℝ
abbrev Line := AffineSubspace ℝ Pt
abbrev Row := Record Pt Pt Pt
abbrev Key := Anchor Pt Pt
abbrev Table := LatinTable Pt Pt Pt

def lineOf (t : Row) : Line := line[ℝ, t.1, t.2.1]
def mark (t : Row) : Fin 3 → Pt := ![t.1,t.2.1,t.2.2]

structure Planar (A : Finset Pt) (k : ℕ) (L : Table) : Prop where
  cap : AtMostOnLine k A
  rows : L.A ⊆ A
  cols : L.B ⊆ A
  out : L.C ⊆ A
  one : Disjoint L.A L.B
  two : Disjoint L.A L.C
  three : Disjoint L.B L.C
  col : ∀ t ∈ L.T, t.2.2 ∈ line[ℝ, t.1, t.2.1]

variable {A : Finset Pt} {k : ℕ} {L : Table}

lemma Planar.valid (h : Planar A k L) (t : Row) (ht : t ∈ L.T) :
    Function.Injective (mark t) ∧ (∀ i, mark t i ∈ A ∧ mark t i ∈ lineOf t) ∧
      lineOf t = line[ℝ, mark t 0, mark t 1] := by
  rcases t with ⟨x,y,z⟩
  obtain ⟨hx,hy,hz⟩ := (show x ∈ L.A ∧ y ∈ L.B ∧ z ∈ L.C by simpa using L.sub ht)
  have xy : x ≠ y := fun e => disjoint_left.mp h.one hx (e.symm ▸ hy)
  have xz : x ≠ z := fun e => disjoint_left.mp h.two hx (e.symm ▸ hz)
  have yz : y ≠ z := fun e => disjoint_left.mp h.three hy (e.symm ▸ hz)
  refine ⟨?_,?_,rfl⟩
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [mark,xy,Ne.symm xy,xz,Ne.symm xz,yz,Ne.symm yz]
  · intro i
    fin_cases i
    · exact ⟨h.rows hx,left_mem_affineSpan_pair _ _ _⟩
    · exact ⟨h.cols hy,right_mem_affineSpan_pair _ _ _⟩
    · exact ⟨h.out hz,h.col _ ht⟩

/-- A carrier that occurs in the table meets the sample in at most k points.
For noncarriers we use the empty set. -/
def onLine (A : Finset Pt) (L : Table) (ℓ : Line) : Finset Pt :=
  if ℓ ∈ L.T.image lineOf then A.filter (fun x => x ∈ ℓ) else ∅

lemma Planar.cap_line (h : Planar A k L) (ℓ : Line) : (onLine A L ℓ).card ≤ k := by
  unfold onLine
  split
  · next e =>
    obtain ⟨t,_,rfl⟩ := mem_image.mp e
    apply h.cap _ (filter_subset ..)
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨t.1,t.2.1 -ᵥ t.1, fun a ha => ?_⟩
    have ha' : a ∈ line[ℝ,t.1,t.2.1] := (mem_filter.mp ha).2
    rw [← vsub_vadd a t.1,vadd_left_mem_affineSpan_pair] at ha'
    obtain ⟨r,hr⟩ := ha'
    exact ⟨r,by rw [hr,vsub_vadd]⟩
  · simp

lemma Planar.first_two (h : Planar A k L) {t : Row} (ht : t ∈ L.T)
    {ℓ : Line} (he : lineOf t = ℓ) : t.1 ∈ onLine A L ℓ ∧ t.2.1 ∈ onLine A L ℓ := by
  subst ℓ
  rw [onLine,if_pos (mem_image_of_mem _ ht)]
  exact ⟨mem_filter.mpr ((h.valid _ ht).2.1 0),mem_filter.mpr ((h.valid _ ht).2.1 1)⟩

def choices (L : Table) (t : Row) := L.anchors.filter (fun u => L.usable u t)

lemma Planar.collision (h : Planar A k L) (t : Row) (ℓ : Line) :
    ((choices L t).filter (fun u => lineOf (L.dest u t) = ℓ)).card ≤ k * A.card^2 := by
  let hits (x : Pt) := L.anchors.filter (fun u => L.jump u t.1 x)
  have sub : (choices L t).filter (fun u => lineOf (L.dest u t) = ℓ) ⊆
      (onLine A L ℓ).biUnion hits := by
    intro u hu
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
    obtain ⟨ha,um⟩ := mem_filter.mp h₁
    have spec := L.dest_spec um
    exact mem_biUnion.mpr ⟨(L.dest u t).1,(h.first_two spec.2.1 h₂).1,
      mem_filter.mpr ⟨ha,spec.2.2.2.1⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ onLine A L ℓ, L.B.card ^ 2 := sum_le_sum (fun x _ => L.jump_bound t.1 x)
    _ = (onLine A L ℓ).card * L.B.card^2 := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul (h.cap_line ℓ) (Nat.pow_le_pow_left (card_le_card h.cols) 2)

def transfer (L : Table) (a : Option Key) (t : Row) : Row :=
  match a with
  | none => t
  | some u => L.dest u t

def slots (F : Finset Key) : Finset (Option Key) := insert none (F.image some)

lemma slot_count (F : Finset Key) : (slots F).card = F.card+1 := by
  rw [slots,card_insert_of_notMem (by simp),card_image_of_injective F (show Function.Injective (@some Key) from fun _ _ e => Option.some.inj e)]

lemma slot_none (F : Finset Key) : none ∈ slots F := mem_insert_self .. 

lemma slot_some {F : Finset Key} {a : Key} (ha : a ∈ F) : some a ∈ slots F :=
  mem_insert_of_mem (mem_image_of_mem _ ha)

structure Aligned (L : Table) (S : Finset Row) (F : Finset Key) : Prop where
  sub : S ⊆ L.T
  usable : ∀ t ∈ S, ∀ u ∈ F, L.usable u t
  left : ∀ t ∈ S, ∀ u ∈ F, lineOf (L.dest u t) ≠ lineOf t
  sep : ∀ t ∈ S, Set.InjOn (fun u => lineOf (L.dest u t)) (↑F)

variable {S : Finset Row} {F : Finset Key}

lemma Aligned.valid (p : Aligned L S F) {w : Option Key} (hw : w ∈ slots F)
    {t : Row} (ht : t ∈ S) : transfer L w t ∈ L.T := by
  cases w with
  | none => exact p.sub ht
  | some u =>
    have hu : u ∈ F := by simpa [slots] using hw
    exact (L.dest_spec (p.usable _ ht _ hu)).2.1

lemma Aligned.injective (p : Aligned L S F) {w : Option Key} (hw : w ∈ slots F) :
    Set.InjOn (transfer L w) (↑S) := by
  cases w with
  | none => exact fun _ _ _ _ e => e
  | some u =>
    intro t ht v hv e
    have hu : u ∈ F := by simpa [slots] using hw
    have eq : L.dest u t = L.dest u v := e
    obtain ⟨x,y,z⟩ := L.aligned (p.usable t ht u hu) (p.usable v hv u hu)
    exact Prod.ext (x.mp (by rw [eq])) (Prod.ext (y.mp (by rw [eq])) (z.mp (by rw [eq])))

lemma Aligned.distinct (p : Aligned L S F) {t : Row} (ht : t ∈ S)
    {a b : Option Key} (ha : a ∈ slots F) (hb : b ∈ slots F)
    (e : lineOf (transfer L a t) = lineOf (transfer L b t)) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (p.left t ht _ (by simpa [slots] using hb) e.symm).elim
  · exact (p.left t ht _ (by simpa [slots] using ha) e).elim
  · exact congrArg some (p.sep t ht (by simpa [slots] using ha) (by simpa [slots] using hb) e)

lemma Aligned.marks (p : Aligned L S F) {a : Key} (ha : a ∈ F)
    (i : Fin 3) (t : Row) (ht : t ∈ S) (v : Row) (hv : v ∈ S) :
    mark (L.dest a t) i = mark (L.dest a v) i ↔ mark t i = mark v i := by
  obtain ⟨x,y,z⟩ := L.aligned (p.usable t ht _ ha) (p.usable v hv _ ha)
  fin_cases i
  · exact x
  · exact y
  · exact z

lemma Planar.fiber (h : Planar A k L) (p : Aligned L S F) {w : Option Key} (hw : w ∈ slots F)
    (ℓ : Line) : (S.filter (fun t => lineOf (transfer L w t) = ℓ)).card ≤ k^2 := by
  calc
    _ ≤ (onLine A L ℓ ×ˢ onLine A L ℓ).card := by
      apply card_le_card_of_injOn (fun t => ((transfer L w t).1,(transfer L w t).2.1))
      · intro t ht
        obtain ⟨ht',e⟩ := mem_filter.mp ht
        exact mem_product.mpr (h.first_two (p.valid hw ht') e)
      · intro t ht v hv e
        obtain ⟨t₁,_⟩ := mem_filter.mp ht
        obtain ⟨v₁,_⟩ := mem_filter.mp hv
        apply p.injective hw t₁ v₁
        have ht' := p.valid hw t₁
        have hv' := p.valid hw v₁
        change ((transfer L w t).1,(transfer L w t).2.1) =
          ((transfer L w v).1,(transfer L w v).2.1) at e
        generalize transfer L w t = x at ht' e ⊢
        generalize transfer L w v = y at hv' e ⊢
        rcases x with ⟨u,i,g⟩
        rcases y with ⟨v,j,h⟩
        change (u,i) = (v,j) at e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        rw [L.xy _ _ _ _ ht' hv']
    _ = (onLine A L ℓ).card^2 := by rw [card_product,sq]
    _ ≤ _ := Nat.pow_le_pow_left (h.cap_line ℓ) 2

def actual (L : Table) (w : Option Key × Row) := lineOf (transfer L w.1 w.2)

structure Packed (L : Table) (S : Finset Row) (F : Finset Key) : Prop extends Aligned L S F where
  unique : Set.InjOn (actual L) (↑(slots F ×ˢ S))

lemma Planar.pack (h : Planar A k L) (p : Aligned L S F) :
    ∃ R ⊆ S, S.card ≤ R.card * ((F.card + 1)^2 * k^2) ∧ Packed L R F := by
  obtain ⟨R,rs,large,uniq⟩ := Transfer.packing S (slots F)
    (fun w t => lineOf (transfer L w t)) (k^2) ⟨none,slot_none _⟩
    (fun _ hw => h.fiber p hw)
  rw [slot_count] at large
  refine ⟨R,rs,large,⟨⟨rs.trans p.sub,fun t ht => p.usable t (rs ht),
    fun t ht => p.left t (rs ht),fun t ht => p.sep t (rs ht)⟩,?_⟩⟩
  rintro ⟨i,u⟩ hu ⟨j,v⟩ hv e
  obtain ⟨hi,h₁⟩ := mem_product.mp hu
  obtain ⟨hj,h₂⟩ := mem_product.mp hv
  have eq := uniq u h₁ v h₂ i hi j hj e
  subst v
  exact Prod.ext (p.distinct (rs h₁) hi hj e) rfl

def scale (δ : ℝ) (k m : ℕ) : ℝ :=
  (δ/2 * (δ/4)^m) / (((m : ℝ)+1)^2 * (k : ℝ)^2)

lemma scale_pos {δ : ℝ} (hδ : 0 < δ) (hk : 0 < k) (m : ℕ) : 0 < scale δ k m := by
  unfold scale
  positivity

/-- High energy forces an arbitrary fixed number of disjoint families
of aligned joins on one dense subfamily, even for a table with more than one
ordered triple per line. -/
theorem many_joins (h : Planar A k L) {δ : ℝ} (hδ : 0 < δ) (hk : 0 < k)
    (m : ℕ) (hn : 0 < A.card) (size : (m : ℝ) * k ≤ δ/4 * A.card)
    (many : δ * (A.card : ℝ)^5 ≤ L.energy) :
    ∃ (R : Finset Row) (F : Finset Key), F.card = m ∧
      scale δ k m * (A.card : ℝ)^2 ≤ R.card ∧ Packed L R F := by
  have ht : L.T.card ≤ A.card^2 := by
    rw [sq]
    exact L.size.trans (Nat.mul_le_mul (card_le_card h.rows) (card_le_card h.cols))
  have ha : L.anchors.card ≤ A.card^3 := by
    rw [anchors,card_product,card_product,show A.card^3 = A.card * (A.card * A.card) by ring]
    exact Nat.mul_le_mul (card_le_card h.rows)
      (Nat.mul_le_mul (card_le_card h.rows) (card_le_card h.cols))
  obtain ⟨S,st,hs,F,hF,good⟩ := Transfer.choose_many L.T L.anchors (choices L)
    lineOf (fun u t => lineOf (L.dest u t)) m A.card k hn hδ ht ha
    (fun _ _ => filter_subset ..) (many.trans (Nat.cast_le.mpr L.energy_le_moves))
    (fun t _ => h.collision t) size
  have aligned : Aligned L S F := ⟨st,
    fun t ht u hu => (mem_filter.mp ((good t ht).2.1 u hu).1).2,
    fun t ht u hu => ((good t ht).2.1 u hu).2,fun t ht => (good t ht).2.2⟩
  obtain ⟨R,_,bound,hr⟩ := h.pack aligned
  refine ⟨R,F,hF,?_,hr⟩
  rw [scale,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [hF] at bound
  exact hs.trans (by exact_mod_cast bound)

def decoded (L : Table) (S : Finset Row) (F : Finset Key) (ℓ : Line) :=
  Function.invFunOn (actual L) (↑(slots F ×ˢ S)) ℓ

def points (L : Table) (S : Finset Row) (F : Finset Key) (ℓ : Line) :=
  let w := decoded L S F ℓ
  mark (transfer L w.1 w.2)

def send (L : Table) (S : Finset Row) (F : Finset Key) (a : Key) (ℓ : Line) : Line :=
  actual L (some a,(decoded L S F ℓ).2)

lemma Packed.decode (p : Packed L S F) {i : Option Key} (hi : i ∈ slots F)
    {t : Row} (ht : t ∈ S) : decoded L S F (actual L (i,t)) = (i,t) :=
  p.unique.leftInvOn_invFunOn (show (i,t) ∈ slots F ×ˢ S from mem_product.mpr ⟨hi,ht⟩)

lemma Packed.code (p : Packed L S F) {i : Option Key} (hi : i ∈ slots F)
    {t : Row} (ht : t ∈ S) :
    points L S F (actual L (i,t)) = mark (transfer L i t) := by
  simp only [points,p.decode hi ht]

lemma Packed.base (p : Packed L S F) {t : Row} (ht : t ∈ S) :
    points L S F (lineOf t) = mark t := p.code (slot_none _) ht

lemma Packed.apply (p : Packed L S F) (u : Key) {t : Row} (ht : t ∈ S) :
    send L S F u (lineOf t) = actual L (some u,t) := by
  change actual L (some u,(decoded L S F (actual L (none,t))).2) = _
  rw [p.decode (slot_none _) ht]

lemma Packed.separated (p : Packed L S F) {a b : Key} (ha : a ∈ F) (hb : b ∈ F)
    {t v : Row} (ht : t ∈ S) (hv : v ∈ S)
    (e : send L S F a (lineOf t) = send L S F b (lineOf v)) : a = b := by
  rw [p.apply _ ht,p.apply _ hv] at e
  exact Option.some.inj (Prod.mk.inj (p.unique (mem_product.mpr ⟨slot_some ha,ht⟩)
    (mem_product.mpr ⟨slot_some hb,hv⟩) e)).1

lemma Packed.disjoint (p : Packed L S F) {a : Key} (ha : a ∈ F) {t : Row} (ht : t ∈ S) :
    send L S F a (lineOf t) ∉ S.image lineOf := by
  rw [p.apply _ ht]
  intro h
  obtain ⟨v,hv,e⟩ := mem_image.mp h
  have eq : (none,v) = (some a,t) :=
    p.unique (mem_product.mpr ⟨slot_none _,hv⟩) (mem_product.mpr ⟨slot_some ha,ht⟩) e
  cases eq

/-- Pass from a packed family to a single marking on the actual line set.
The pivot is always slot 1 in zero-based indexing. -/
lemma Packed.to_lines (p : Packed L S F) (h : Planar A k L) (sn : S.Nonempty) :
    ∃ (T : Finset Line) (g : Line → Fin 3 → Pt),
      (∀ ℓ ∈ T, Function.Injective (g ℓ) ∧ (∀ i, g ℓ i ∈ A ∧ g ℓ i ∈ ℓ) ∧
        ℓ = line[ℝ, g ℓ 0, g ℓ 1]) ∧
      ∃ D ⊆ T, D.card = S.card ∧ ∃ G : Finset (Line → Line), G.card = F.card ∧
        (∀ f ∈ G, (∀ u ∈ D, f u ∈ T ∧ f u ∉ D ∧ g (f u) 1 = g u 1) ∧
          ∀ i, ∀ u ∈ D, ∀ v ∈ D, g (f u) i = g (f v) i ↔ g u i = g v i) ∧
        (∀ f ∈ G, ∀ j ∈ G, ∀ u ∈ D, ∀ v ∈ D, f u = j v → f = j) := by
  let T := (slots F ×ˢ S).image (actual L)
  have inside {i : Option Key} (hi : i ∈ slots F) {t : Row} (ht : t ∈ S) :
      actual L (i,t) ∈ T := mem_image_of_mem _ (mem_product.mpr ⟨hi,ht⟩)
  refine ⟨T,points L S F,?_,S.image lineOf,?_,?_,F.image (send L S F),?_,?_,?_⟩
  · intro ℓ hl
    obtain ⟨⟨i,t⟩,hit,rfl⟩ := mem_image.mp hl
    obtain ⟨hi,ht⟩ := mem_product.mp hit
    rw [p.code hi ht]
    exact h.valid _ (p.toAligned.valid hi ht)
  · intro ℓ hl
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
    exact inside (slot_none _) ht
  · apply card_image_of_injOn
    intro t ht v hv e
    have eq : (none,t) = (none,v) :=
      p.unique (mem_product.mpr ⟨slot_none _,ht⟩) (mem_product.mpr ⟨slot_none _,hv⟩) e
    exact (Prod.mk.inj eq).2
  · apply card_image_of_injOn
    intro a ha b hb e
    obtain ⟨w,hw⟩ := sn
    exact p.separated ha hb hw hw (congrFun e _)
  · intro f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    constructor
    · intro ℓ hl
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
      refine ⟨by rw [p.apply _ ht]; exact inside (slot_some ha) ht,p.disjoint ha ht,?_⟩
      rw [p.apply _ ht,p.code (slot_some ha) ht,p.base ht]
      exact (L.dest_spec (p.usable _ ht _ ha)).2.2.1.symm
    · intro i ℓ hl d hd
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
      rw [p.apply _ ht,p.apply _ hv,p.code (slot_some ha) ht,p.code (slot_some ha) hv,
          p.base ht,p.base hv]
      exact p.toAligned.marks ha i t ht v hv
  · intro f hf j hj u hu v hv e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact congrArg (send L S F) (p.separated ha hb ht hw e)

#print axioms many_joins
#print axioms Packed.to_lines
end
end OrchardRoots.Energy
