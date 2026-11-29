import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R2
import Mathlib

/-! A finite projective chart at two prescribed pivots. -/
open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R7

namespace FinitePivotChart
noncomputable section

def det (a b p : ℝ²) := (b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
def num (a b o p : ℝ²) := (b 0-a 0)*(p 0-o 0)+(b 1-a 1)*(p 1-o 1)
def size (a b : ℝ²) := num a b a b
def coord (a b o p : ℝ²) := num a b o p / det a b p
def chart (a b p : ℝ²) := (coord a b a p, coord a b b p)

lemma pos {a b : ℝ²} (ne : a ≠ b) : 0 < size a b := by
  unfold size num
  by_contra! h
  apply ne
  apply r2_ext <;> nlinarith [sq_nonneg (b 0-a 0), sq_nonneg (b 1-a 1),
    sq_pos_of_ne_zero (a := b 0-a 0), sq_pos_of_ne_zero (a := b 1-a 1)]

lemma line_test {a b p : ℝ²} (ne : a ≠ b) : p ∈ line[ℝ,a,b] ↔ det a b p = 0 := by
  rw [mem_line_iff_collinear_triple ne,collinear_triple_iff_det_zero]; rfl

lemma fiber {a b o p q : ℝ²} (ne : a ≠ b) (ho : o=a ∨ o=b)
    (hp : det a b p ≠ 0) (hq : det a b q ≠ 0) :
    coord a b o p = coord a b o q ↔ det o p q = 0 := by
  rw [coord,coord,div_eq_div_iff hp hq,← sub_eq_zero]
  have id : num a b o p * det a b q - num a b o q * det a b p =
      size a b * det o p q := by rcases ho with rfl | rfl <;> unfold size num det <;> ring
  rw [id,mul_eq_zero]
  simp [(pos ne).ne']

lemma chart_inj {a b p q : ℝ²} (ne : a ≠ b)
    (hp : det a b p ≠ 0) (hq : det a b q ≠ 0) (eq : chart a b p = chart a b q) : p=q := by
  have u := (fiber ne (Or.inl rfl) hp hq).mp (congrArg Prod.fst eq)
  have v := (fiber ne (Or.inr rfl) hp hq).mp (congrArg Prod.snd eq)
  apply r2_ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show det a b p * (p 0-q 0) = 0 by
      unfold det at *; linear_combination (p 0-a 0)*v - (p 0-b 0)*u)).resolve_left hp
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show det a b p * (p 1-q 1) = 0 by
      unfold det at *; linear_combination (p 1-a 1)*v - (p 1-b 1)*u)).resolve_left hp

def area (p q r : ℝ × ℝ) := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
lemma transfer {a b p q r : ℝ²} (ne : a ≠ b) (hp : det a b p ≠ 0)
    (hq : det a b q ≠ 0) (hr : det a b r ≠ 0) :
    area (chart a b p) (chart a b q) (chart a b r) = 0 ↔ det p q r = 0 := by
  have h : area (chart a b p) (chart a b q) (chart a b r) =
      size a b ^ 2 * det p q r / (det a b p * det a b q * det a b r) := by
    unfold area chart coord
    dsimp only
    field_simp [hp,hq,hr]
    unfold size num det
    ring
  rw [h]; simp [hp,hq,hr,(pos ne).ne']

lemma cap_line {W S : Finset ℝ²} (cap : NonCollinearFor 5 (W : Set ℝ²))
    (sw : S ⊆ W) {p q : ℝ²} (on : ∀ z ∈ S, z ∈ line[ℝ,p,q]) : S.card ≤ 4 := by
  classical
  by_contra! bad
  obtain ⟨A,sub,card⟩ := exists_subset_card_eq (s := S) (show 5 ≤ S.card by omega)
  apply cap A (fun z hz => sw (sub hz)) A.finite_toSet (by simpa using card)
  apply (show Collinear ℝ (line[ℝ,p,q] : Set ℝ²) from by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ p q)]
    refine ⟨q -ᵥ p, ?_⟩
    intro z hz
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
    exact ⟨t, AffineMap.lineMap_apply ..⟩).subset
  exact fun z hz => on z (sub hz)

lemma cap_det {W S : Finset ℝ²} (cap : NonCollinearFor 5 (W : Set ℝ²))
    (sw : S ⊆ W) (on : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, det p q r = 0) : S.card ≤ 4 := by
  by_cases h : 1 < S.card
  · obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp h
    exact cap_line cap sw (fun r hr => (line_test ne).mpr (on p hp q hq r hr))
  · omega

lemma affine_on {p q : ℝ²} (ne : p 0 ≠ q 0) (f : ℝ² → ℝ)
    (lin : ∀ t, f (AffineMap.lineMap p q t) = t*(f q-f p)+f p) :
    ∃ u v : ℝ, ∀ z ∈ line[ℝ,p,q], f z = u*z 0+v := by
  let u := (f q-f p)/(q 0-p 0)
  refine ⟨u,f p-u*p 0,?_⟩
  intro z hz
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  rw [lin,lineMap_coord]
  dsimp [u]
  field_simp [sub_ne_zero.mpr ne.symm]
  ring

lemma mobius_on (a b o p q : ℝ²) (ne : p 0 ≠ q 0) :
    ∃ A B C D : ℝ, ∀ z ∈ line[ℝ,p,q],
      num a b o z = A*z 0+B ∧ det a b z = C*z 0+D := by
  obtain ⟨A,B,h⟩ := affine_on ne (num a b o) (by intro t; unfold num; rw [lineMap_coord,lineMap_coord]; ring)
  obtain ⟨C,D,g⟩ := affine_on ne (det a b) (by intro t; unfold det; rw [lineMap_coord,lineMap_coord]; ring)
  exact ⟨A,B,C,D,fun z hz => ⟨h z hz,g z hz⟩⟩

lemma det_cycle (p q r : ℝ²) : det p q r = det q r p := by unfold det; ring

structure Panel (W : Finset ℝ²) (K : (Fin 4 → ℝ) → Prop) (L : AffineSubspace ℝ ℝ²) where
  line : L ∈ linesWithPointsFor 4 (W : Set ℝ²)
  q : Fin 4 → ℝ²
  mem : ∀ i, q i ∈ W ∧ q i ∈ L
  inj : Function.Injective (fun i => q i 0)
  shape : K (fun i => q i 0)

namespace Panel
variable {W : Finset ℝ²} {K : (Fin 4 → ℝ) → Prop} {L : AffineSubspace ℝ ℝ²}
variable (s : Panel W K L)
lemma points : Function.Injective s.q := fun _ _ h => s.inj (congrArg (fun p : ℝ² => p 0) h)
lemma covers {p : ℝ²} (pw : p ∈ W) (pl : p ∈ L) : ∃ i, s.q i = p := by
  classical
  have sub : univ.image s.q ⊆ W.filter (fun p => p ∈ L) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr (s.mem i)
  have eq := eq_of_subset_of_card_le sub (by rw [four_points s.line,card_image_of_injective _ s.points]; decide)
  obtain ⟨i,_,h⟩ := mem_image.mp (eq.symm ▸ mem_filter.mpr ⟨pw,pl⟩ : p ∈ univ.image s.q)
  exact ⟨i,h⟩

include s in
lemma distinct {a b o p q : ℝ²} (ab : a ≠ b) (ho : o=a ∨ o=b) (ol : o ∉ L)
    (pl : p ∈ L) (ql : q ∈ L) (pq : p ≠ q) (hp : det a b p ≠ 0) (hq : det a b q ≠ 0) :
    coord a b o p ≠ coord a b o q := by
  intro eq
  apply ol
  rw [← line_through s.line pl ql pq,line_test pq,← det_cycle o p q]
  exact (fiber ab ho hp hq).mp eq

lemma parameters (a b o : ℝ²) : ∃ A B C D : ℝ, ∀ i,
    num a b o (s.q i) = A*s.q i 0+B ∧ det a b (s.q i) = C*s.q i 0+D := by
  have ne : s.q 0 0 ≠ s.q 1 0 := s.inj.ne (by decide : (0 : Fin 4) ≠ 1)
  obtain ⟨A,B,C,D,h⟩ := mobius_on a b o (s.q 0) (s.q 1) ne
  exact ⟨A,B,C,D,fun i => h _ ((line_through s.line (s.mem 0).2 (s.mem 1).2
    (s.points.ne (by decide))).symm ▸ (s.mem i).2)⟩

end Panel

def Stable (K : (Fin 4 → ℝ) → Prop) := ∀ (x : Fin 4 → ℝ) (a b c d : ℝ),
  a*d-b*c ≠ 0 → (∀ i, c*x i+d ≠ 0) → K x → K (fun i => (a*x i+b)/(c*x i+d))
def Trace (K : (Fin 4 → ℝ) → Prop) (V : (Fin 3 → ℝ) → Prop) :=
  ∀ (x : Fin 4 → ℝ), Function.Injective x → ∀ (u : Fin 4) (a b c d : ℝ),
    a*d-b*c ≠ 0 → c*x u+d=0 → (∀ i, i ≠ u → c*x i+d ≠ 0) → K x →
    ∃ s : Fin 3 → Fin 4, Function.Injective s ∧ (∀ i, s i ≠ u) ∧
      V (fun i => (a*x (s i)+b)/(c*x (s i)+d))

lemma mob_det {a b c d x y : ℝ} (hx : c*x+d ≠ 0) (hy : c*y+d ≠ 0)
    (ne : (a*x+b)/(c*x+d) ≠ (a*y+b)/(c*y+d)) : a*d-b*c ≠ 0 := by
  intro h
  apply ne
  apply sub_eq_zero.mp
  rw [RatioPencil101.difference _ _ _ _ _ _ hx hy,h,zero_mul,zero_div]

def graph (l p : ℝ × ℝ) := p.2 = l.1*p.1+l.2
lemma graph_area {l p q r : ℝ × ℝ} (h : graph l p) (g : graph l q) (f : graph l r) :
    area p q r = 0 := by unfold area; rw [h,g,f]; ring

lemma ordinary {W K L} (s : Panel W K L) {a b : ℝ²} (ab : a ≠ b) (al : a ∉ L)
    (allf : ∀ p ∈ W, p ∈ L → det a b p ≠ 0) (stab : Stable K) :
    ∃ l, (∀ p ∈ W, det a b p ≠ 0 → (graph l (chart a b p) ↔ p ∈ L)) ∧
      Function.Injective (fun i => (chart a b (s.q i)).1) ∧ K (fun i => (chart a b (s.q i)).1) := by
  let q := fun i => chart a b (s.q i)
  have fin i := allf _ (s.mem i).1 (s.mem i).2
  have inj : Function.Injective (fun i => (q i).1) := by
    intro i j eq
    by_contra h
    exact s.distinct ab (Or.inl rfl) al (s.mem i).2 (s.mem j).2 (s.points.ne h) (fin i) (fin j) eq
  obtain ⟨A,B,C,D,h⟩ := s.parameters a b a
  have den i : C*s.q i 0+D ≠ 0 := (h i).2 ▸ fin i
  have val i : (q i).1 = (A*s.q i 0+B)/(C*s.q i 0+D) := by
    change num _ _ _ _ / det _ _ _ = _; rw [(h i).1,(h i).2]
  have nz := inj.ne (by decide : (0:Fin 4) ≠ 1)
  have hdet := mob_det (a := A) (b := B) (den 0) (den 1) (by simpa only [← val] using nz)
  let m := ((q 1).2-(q 0).2)/((q 1).1-(q 0).1)
  let l := (m,(q 0).2-m*(q 0).1)
  refine ⟨l,?_,inj,?_⟩
  · intro p _ hp
    rw [← line_through s.line (s.mem 0).2 (s.mem 1).2 (s.points.ne (by decide)),
      line_test (s.points.ne (by decide)), ← transfer ab (fin 0) (fin 1) hp]
    change (chart a b p).2 = m*(chart a b p).1+((q 0).2-m*(q 0).1) ↔ area (q 0) (q 1) _ = 0
    unfold m area
    field_simp [sub_ne_zero.mpr nz.symm]
    constructor <;> intro hh <;> linear_combination hh
  · change K (fun i => (q i).1)
    simpa only [val] using stab _ A B C D hdet den s.shape

lemma pencil {W K L V} (s : Panel W K L) {a b o z p : ℝ²} (ab : a ≠ b)
    (ho : o=a ∨ o=b) (hz : z=a ∨ z=b) (ol : o ∈ L) (zl : z ∉ L)
    (ow : o ∈ W) (pw : p ∈ W) (pl : p ∈ L) (pf : det a b p ≠ 0)
    (onlyPole : ∀ v ∈ L, det a b v = 0 → v=o) (tr : Trace K V) :
    ∃ f : Fin 3 → ℝ², (∀ i, f i ∈ W ∧ det a b (f i) ≠ 0 ∧ coord a b o (f i)=coord a b o p) ∧
      V (fun i => coord a b z (f i)) ∧ p ∈ Set.range f := by
  classical
  obtain ⟨u,hu⟩ := s.covers ow ol
  obtain ⟨A,B,C,D,h⟩ := s.parameters a b z
  have pole : det a b o = 0 := by rcases ho with rfl|rfl <;> unfold det <;> ring
  have fin (i) (hi : i ≠ u) : det a b (s.q i) ≠ 0 := by
    intro bad; exact hi (s.points ((onlyPole _ (s.mem i).2 bad).trans hu.symm))
  have den i (hi : i ≠ u) : C*s.q i 0+D ≠ 0 := (h i).2 ▸ fin i hi
  have val i : coord a b z (s.q i) = (A*s.q i 0+B)/(C*s.q i 0+D) := by
    unfold coord; rw [(h i).1,(h i).2]
  obtain ⟨i,j,iu,ju,ij⟩ : ∃ i j : Fin 4, i ≠ u ∧ j ≠ u ∧ i ≠ j := by fin_cases u <;> decide
  have ne := s.distinct ab hz zl (s.mem i).2 (s.mem j).2 (s.points.ne ij) (fin i iu) (fin j ju)
  rw [val,val] at ne
  obtain ⟨t,ti,tu,tv⟩ := tr _ s.inj u A B C D (mob_det (den i iu) (den j ju) ne)
    (by rw [← (h u).2,hu,pole]) den s.shape
  refine ⟨fun i => s.q (t i),?_,by simpa only [val] using tv,?_⟩
  · intro k
    refine ⟨(s.mem _).1,fin _ (tu k), (fiber ab ho (fin _ (tu k)) pf).mpr ?_⟩
    by_cases eq : s.q (t k) = p
    · rw [eq]; unfold det; ring
    rw [det_cycle,← line_test eq,line_through s.line (s.mem _).2 pl eq]
    exact ol
  · obtain ⟨i,hi⟩ := s.covers pw pl
    have e : univ.image t = univ.erase u := eq_of_subset_of_card_le
      (by intro j hj; obtain ⟨k,_,rfl⟩ := mem_image.mp hj; simp [tu])
      (by rw [card_image_of_injective _ ti]; fin_cases u <;> decide)
    have iu : i ≠ u := by rintro rfl; exact pf (hi ▸ hu ▸ pole)
    obtain ⟨k,_,hk⟩ := mem_image.mp (e.symm ▸ (mem_erase.mpr ⟨iu,mem_univ _⟩))
    exact ⟨k,by change s.q (t k) = p; rw [hk,hi]⟩

lemma image_test {α β} [DecidableEq β] (S : Finset α) (f : α → β) (R : β → Prop)
    [DecidablePred R] : (S.image f).filter R = (S.filter fun z => R (f z)).image f := by
  ext y
  simp only [mem_filter,mem_image]
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,h⟩; exact ⟨z,⟨hz,h⟩,rfl⟩
  · rintro ⟨z,⟨hz,h⟩,rfl⟩; exact ⟨⟨z,hz,rfl⟩,h⟩

lemma axis_cap {a b o : ℝ²} (ab : a ≠ b) (ho : o=a ∨ o=b) {W : Finset ℝ²}
    (cap : NonCollinearFor 5 (W : Set ℝ²)) (ow : o ∈ W) (x : ℝ) :
    ((W.filter fun z => det a b z ≠ 0).filter fun p => coord a b o p = x).card ≤ 3 := by
  classical
  let S := (W.filter fun z => det a b z ≠ 0).filter fun p => coord a b o p = x
  have pole : det a b o = 0 := by rcases ho with rfl|rfl <;> unfold det <;> ring
  have hn : o ∉ S := by simp [S,pole]
  by_cases em : S.Nonempty
  · obtain ⟨p,hp⟩ := em
    obtain ⟨hpf,hpx⟩ := mem_filter.mp hp
    have op : o ≠ p := by rintro rfl; exact hn hp
    have bound : (insert o S).card ≤ 4 := by
      apply cap_line cap (p := o) (q := p)
      · exact insert_subset ow (fun z hz => (mem_filter.mp (mem_filter.mp hz).1).1)
      · intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact left_mem_affineSpan_pair ..
        obtain ⟨hf,hx⟩ := mem_filter.mp hz
        exact (line_test op).mpr ((fiber ab ho (mem_filter.mp hpf).2 (mem_filter.mp hf).2).mp (hpx.trans hx.symm))
    rw [card_insert_of_notMem hn] at bound
    change S.card ≤ 3
    omega
  · change S.card ≤ 3; rw [not_nonempty_iff_eq_empty.mp em]; decide

lemma pole_unique {a b o z p : ℝ²} (ab : a ≠ b) (ho : o=a ∨ o=b) (hz : z=a ∨ z=b)
    (oz : o ≠ z) {W K L} (s : Panel W K L) (ol : o ∈ L) (pl : p ∈ L) (pf : det a b p ≠ 0) :
    z ∉ L ∧ ∀ v ∈ L, det a b v = 0 → v=o := by
  have olab : o ∈ line[ℝ,a,b] := by
    rcases ho with rfl|rfl
    · exact left_mem_affineSpan_pair ..
    · exact right_mem_affineSpan_pair ..
  have zlab : z ∈ line[ℝ,a,b] := by
    rcases hz with rfl|rfl
    · exact left_mem_affineSpan_pair ..
    · exact right_mem_affineSpan_pair ..
  have bad (v : ℝ²) (vl : v ∈ L) (vp : v ∈ line[ℝ,a,b]) (ne : o ≠ v) : False := by
    have eq := line_through s.line ol vl ne
    have incl : L ≤ line[ℝ,a,b] := by
      rw [← eq]; apply affineSpan_le.mpr
      exact Set.pair_subset olab vp
    exact pf ((line_test ab).mp (incl pl))
  exact ⟨fun zl => bad z zl zlab oz, fun v vl vp => by
    by_contra h; exact bad v vl ((line_test ab).mpr vp) (Ne.symm h)⟩

theorem verified : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R2.H1 := by
  classical
  intro K V stab tr W U F a b D cap aw bw ab uw spec rich
  let Z := W.filter fun p => det a b p = 0
  let S := W.filter fun p => det a b p ≠ 0
  let R := U.filter fun p => det a b p ≠ 0
  let f := chart a b
  let make (L) (hL : L ∈ F) : Panel W K L :=
    ⟨(spec L hL).1,(spec L hL).2.choose,(spec L hL).2.choose_spec.1,
      (spec L hL).2.choose_spec.2.1,(spec L hL).2.choose_spec.2.2⟩
  let good (L : AffineSubspace ℝ ℝ²) := ∀ z ∈ W, z ∈ L → det a b z ≠ 0
  let H := F.filter good
  have data (L) (hL : L ∈ H) := ordinary (make L (mem_filter.mp hL).1) ab
    (fun al => (mem_filter.mp hL).2 a aw al (by unfold det; ring)) (mem_filter.mp hL).2 stab
  let g (L) := if h : L ∈ H then (data L h).choose else (0,0)
  have desc L (hL : L ∈ H) : (∀ p ∈ W, det a b p ≠ 0 → (graph (g L) (f p) ↔ p ∈ L)) ∧
      Function.Injective (fun i => (f ((make L (mem_filter.mp hL).1).q i)).1) ∧
      K (fun i => (f ((make L (mem_filter.mp hL).1).q i)).1) := by
    simpa only [g,dif_pos hL] using (data L hL).choose_spec
  have ginj : Set.InjOn g (H : Set _) := by
    intro L hL M hM eq
    let s := make L (mem_filter.mp hL).1
    have inside i : s.q i ∈ M := ((desc M hM).1 _ (s.mem i).1 ((mem_filter.mp hL).2 _ (s.mem i).1 (s.mem i).2)).mp
      (eq ▸ ((desc L hL).1 _ (s.mem i).1 ((mem_filter.mp hL).2 _ (s.mem i).1 (s.mem i).2)).mpr (s.mem i).2)
    exact (line_through s.line (s.mem 0).2 (s.mem 1).2 (s.points.ne (by decide))).symm.trans
      (line_through (make M (mem_filter.mp hM).1).line (inside 0) (inside 1) (s.points.ne (by decide)))
  have zcap : Z.card ≤ 4 := cap_line cap (filter_subset ..) (fun z hz => (line_test ab).mpr (mem_filter.mp hz).2)
  have finj : Set.InjOn f (S : Set _) := fun _ hp _ hq => chart_inj ab (mem_filter.mp hp).2 (mem_filter.mp hq).2
  have rs : R ⊆ S := fun _ hp => mem_filter.mpr ⟨uw (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  refine ⟨S.image f,H.image g,R.image f,card_image_le.trans (card_le_card (filter_subset ..)),?_,
    image_subset_image rs,?_,?_,?_,?_⟩
  · rw [card_image_of_injOn (finj.mono rs)]
    have sub : U ⊆ R ∪ Z := by intro z hz; by_cases h : det a b z = 0 <;> simp [R,Z,h,hz,uw hz]
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left zcap _))
  · intro x
    constructor
    · rw [image_test]; exact card_image_le.trans (axis_cap ab (Or.inl rfl) cap aw x)
    · rw [image_test]; exact card_image_le.trans (axis_cap ab (Or.inr rfl) cap bw x)
  · intro l
    rw [image_test]
    apply card_image_le.trans
    apply cap_det cap (fun z hz => (mem_filter.mp (mem_filter.mp hz).1).1)
    intro p hp q hq r hr
    exact (transfer ab (mem_filter.mp (mem_filter.mp hp).1).2 (mem_filter.mp (mem_filter.mp hq).1).2
      (mem_filter.mp (mem_filter.mp hr).1).2).mp (graph_area (mem_filter.mp hp).2 (mem_filter.mp hq).2 (mem_filter.mp hr).2)
  · intro l hl
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hl
    let s := make L (mem_filter.mp hL).1
    refine ⟨fun i => f (s.q i),?_,(desc L hL).2⟩
    intro i
    have hf := (mem_filter.mp hL).2 _ (s.mem i).1 (s.mem i).2
    exact ⟨mem_image_of_mem _ (mem_filter.mpr ⟨(s.mem i).1,hf⟩), ((desc L hL).1 _ (s.mem i).1 hf).mpr (s.mem i).2⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨pu,pf⟩ := mem_filter.mp hp
    have pw := uw pu
    obtain ⟨⟨L,hL,al,pl⟩,⟨M,hM,bm,pm⟩,deg⟩ := rich p pu
    have ainfo := pole_unique ab (Or.inl rfl) (Or.inr rfl) ab (make L hL) al pl pf
    have binfo := pole_unique ab (Or.inr rfl) (Or.inl rfl) ab.symm (make M hM) bm pm pf
    obtain ⟨v,hv,vV,⟨i,vi⟩⟩ := pencil (make L hL) ab (Or.inl rfl) (Or.inr rfl) al ainfo.1 aw pw pl pf ainfo.2 tr
    obtain ⟨u,hu,uV,⟨j,uj⟩⟩ := pencil (make M hM) ab (Or.inr rfl) (Or.inl rfl) bm binfo.1 bw pw pm pf binfo.2 tr
    constructor
    · refine ⟨fun i => (f (u i)).1,fun i => (f (v i)).2,uV,vV,?_,⟨j,congrArg (fun z => (f z).1) uj⟩,⟨i,congrArg (fun z => (f z).2) vi⟩⟩
      intro k
      constructor
      · exact mem_image.mpr ⟨u k,mem_filter.mpr ⟨(hu k).1,(hu k).2.1⟩,Prod.ext rfl (hu k).2.2⟩
      · exact mem_image.mpr ⟨v k,mem_filter.mpr ⟨(hv k).1,(hv k).2.1⟩,Prod.ext (hv k).2.2 rfl⟩
    · let hit := H.filter fun L => p ∈ L
      have incl : hit.image g ⊆ (H.image g).filter (fun l => graph l (f p)) := by
        intro z hz
        obtain ⟨L,hh,rfl⟩ := mem_image.mp hz
        obtain ⟨hL,pl⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨mem_image_of_mem _ hL,((desc L hL).1 p pw pf).mpr pl⟩
      have cost := card_le_card incl
      rw [card_image_of_injOn (ginj.mono (filter_subset ..))] at cost
      have sub : F.filter (fun L => p ∈ L) ⊆ hit ∪ Z.image (fun z => line[ℝ,p,z]) := by
        intro L hh
        obtain ⟨hL,pl⟩ := mem_filter.mp hh
        by_cases ok : good L
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hL,ok⟩,pl⟩)
        · change ¬ ∀ z ∈ W, z ∈ L → det a b z ≠ 0 at ok
          push Not at ok
          obtain ⟨z,zw,zl,pole⟩ := ok
          exact mem_union_right _ (mem_image.mpr ⟨z,mem_filter.mpr ⟨zw,pole⟩,
            line_through (make L hL).line pl zl (fun eq => pf (eq ▸ pole))⟩)
      exact deg.trans ((card_le_card sub).trans ((card_union_le ..).trans
        (Nat.add_le_add cost (card_image_le.trans zcap))))

end
end FinitePivotChart

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R2.H1 := FinitePivotChart.verified
