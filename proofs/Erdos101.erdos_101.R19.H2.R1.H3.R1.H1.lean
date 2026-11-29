import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1_H3_R1

/-! Four-color separation of the seed supports of original indexed carriers. -/

open Finset
open scoped Classical

namespace SeedSeparation

private theorem collision_cost {α β : Type} [DecidableEq α]
    (P W : Finset α) (G : Finset β) (B : β → Finset α) (S : α → Finset α)
    (sub : ∀ f ∈ G, B f ⊆ P)
    (linear : ∀ f ∈ G, ∀ g ∈ G, f ≠ g → ∀ p ∈ B f, ∀ q ∈ B f,
      p ∈ B g → q ∈ B g → p = q)
    (support : ∀ p ∈ G.biUnion B, S p ⊆ W ∧ (S p).card ≤ 4)
    (load : ∀ a ∈ W, ((G.biUnion B).filter fun p => a ∈ S p).card ≤ 4 * W.card) :
    (G.filter fun f => ∃ p ∈ B f, ∃ q ∈ B f, p ≠ q ∧ (S p ∩ S q).Nonempty).card
      ≤ 16 * P.card * W.card := by
  classical
  let V := G.biUnion B
  let peers (p : α) := (S p).biUnion fun a => V.filter fun q => a ∈ S q
  let pairs := V.biUnion fun p => (peers p).image (Prod.mk p)
  have near (p) (hp : p ∈ V) : (peers p).card ≤ 16 * W.card := by
    calc
      _ ≤ ∑ a ∈ S p, (V.filter fun q => a ∈ S q).card := card_biUnion_le
      _ ≤ ∑ _a ∈ S p, 4 * W.card :=
        sum_le_sum fun a ha => load a ((support p hp).1 ha)
      _ = (S p).card * (4 * W.card) := by simp
      _ ≤ 16 * W.card := by have h := Nat.mul_le_mul_right (4 * W.card) (support p hp).2; omega
  have vp : V ⊆ P := by intro p hp; obtain ⟨f,hf,hp⟩ := mem_biUnion.mp hp; exact sub f hf hp
  have budget : pairs.card ≤ 16 * P.card * W.card := by
    calc
      _ ≤ ∑ p ∈ V, ((peers p).image (Prod.mk p)).card := card_biUnion_le
      _ ≤ ∑ _p ∈ V, 16 * W.card := sum_le_sum fun p hp => card_image_le.trans (near p hp)
      _ = V.card * (16 * W.card) := by simp
      _ ≤ _ := by have h := Nat.mul_le_mul_right (16 * W.card) (card_le_card vp); nlinarith
  let blocks (t : α × α) := G.filter fun f => t.1 ≠ t.2 ∧ t.1 ∈ B f ∧ t.2 ∈ B f
  have uniqueBlock (t) : (blocks t).card ≤ 1 := by
    apply card_le_one.mpr
    intro f hf g hg
    obtain ⟨hf,hne,hp,hq⟩ := mem_filter.mp hf
    obtain ⟨hg,_,hp',hq'⟩ := mem_filter.mp hg
    by_contra h
    exact hne (linear f hf g hg h _ hp _ hq hp' hq')
  apply le_trans (card_le_card (t := pairs.biUnion blocks) ?_)
  · calc
      _ ≤ ∑ t ∈ pairs, (blocks t).card := card_biUnion_le
      _ ≤ ∑ _t ∈ pairs, 1 := sum_le_sum fun t _ => uniqueBlock t
      _ = pairs.card := by simp
      _ ≤ _ := budget
  · intro f hf
    obtain ⟨hf,p,hp,q,hq,hn,a,ha⟩ := mem_filter.mp hf
    obtain ⟨hap,haq⟩ := mem_inter.mp ha
    apply mem_biUnion.mpr
    refine ⟨(p,q),mem_biUnion.mpr ⟨p,mem_biUnion.mpr ⟨f,hf,hp⟩,?_⟩,
      mem_filter.mpr ⟨hf,hn,hp,hq⟩⟩
    exact mem_image.mpr ⟨q,mem_biUnion.mpr ⟨a,hap,
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨f,hf,hq⟩,haq⟩⟩,rfl⟩

private theorem order_block {α : Type} [DecidableEq α] (b M : Finset α)
    (size : b.card = 4) (marked : 2 ≤ (b ∩ M).card) :
    ∃ v : Fin 4 → α, Function.Injective v ∧ ∀ i, v i ∈ b ∧ (i.val < 2 → v i ∈ M) := by
  classical
  obtain ⟨t,ht,ht2⟩ := exists_subset_card_eq marked
  have tb := ht.trans inter_subset_left
  obtain ⟨p,q,hpq,ht'⟩ := card_eq_two.mp ht2
  have hrest : (b \ t).card = 2 := by rw [card_sdiff_of_subset tb,size,ht2]
  obtain ⟨r,s,hrs,he⟩ := card_eq_two.mp hrest
  have htM := ht.trans inter_subset_right
  have pt : p ∈ t := by simp [ht']
  have qt : q ∈ t := by simp [ht']
  have rr : r ∈ b \ t := by simp [he]
  have ss : s ∈ b \ t := by simp [he]
  obtain ⟨rb,rt⟩ := mem_sdiff.mp rr
  obtain ⟨sb,st⟩ := mem_sdiff.mp ss
  have pr : p ≠ r := fun h => rt (h ▸ pt)
  have ps : p ≠ s := fun h => st (h ▸ pt)
  have qr : q ≠ r := fun h => rt (h ▸ qt)
  have qs : q ≠ s := fun h => st (h ▸ qt)
  refine ⟨![p,q,r,s], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp [tb pt,tb qt,htM pt,htM qt,rb,sb]

/-- Fraction of seed colorings extending specified colors on at most sixteen seeds. -/
private theorem coloring_cost {α : Type} [DecidableEq α] (W : Finset α) (U : Finset W)
    (v : W → Fin 4) (hu : U.card ≤ 16) :
    Fintype.card (W → Fin 4) ≤ 4 ^ 16 *
      (univ.filter fun c : W → Fin 4 => ∀ a ∈ U, c a = v a).card := by
  classical
  have eq : (univ.filter fun c : W → Fin 4 => ∀ a ∈ U, c a = v a) =
      Fintype.piFinset (fun a : W => if a ∈ U then {v a} else univ) := by
    ext c
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h a
      by_cases ha : a ∈ U <;> simp [ha,h]
    · intro h a ha
      simpa [ha] using h a
  rw [eq,Fintype.card_piFinset]
  have prod : (∏ a : W, (if a ∈ U then ({v a} : Finset (Fin 4)) else univ).card) =
      4 ^ (univ \ U).card := by
    simp_rw [apply_ite Finset.card,card_singleton,Finset.card_univ,Fintype.card_fin]
    rw [Finset.prod_ite]
    simp [sdiff_eq_filter]
  rw [prod, Fintype.card_fun,Fintype.card_fin]
  have sum : U.card + (univ \ U).card = Fintype.card W := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]; have := card_le_univ U; omega
  calc
    _ = 4 ^ U.card * 4 ^ (univ \ U).card := by rw [← pow_add,sum]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu)


end SeedSeparation

open SeedSeparation

set_option maxHeartbeats 500000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R1.H1 := by
  classical
  intro α β _ P W M G B S block linear support load
  let clash (f : β) := ∃ p ∈ B f, ∃ q ∈ B f, p ≠ q ∧ (S p ∩ S q).Nonempty
  let clean := G.filter fun f => ¬clash f
  have loss := collision_cost P W G B S (fun f hf => (block f hf).1) linear
    (fun p hp => (support p hp).2) load
  let extend (c : W → Fin 4) (a : α) : Fin 4 := if h : a ∈ W then c ⟨a,h⟩ else 0
  let inheritColor (c : W → Fin 4) (p : α) : Fin 4 :=
    if h : (S p).Nonempty then extend c h.choose else 0
  let hit (f : β) (c : W → Fin 4) := ∀ i : Fin 4, ∃ p ∈ B f,
    inheritColor c p = i ∧ (i.val < 2 → p ∈ M) ∧ ∀ a ∈ S p, extend c a = i
  let C : Finset (W → Fin 4) := univ
  have freq (f) (hf : f ∈ clean) : C.card ≤ 4 ^ 16 * (C.filter (hit f)).card := by
    obtain ⟨hf,hclean⟩ := mem_filter.mp hf
    obtain ⟨v,inj,hv⟩ := order_block (B f) M (block f hf).2.1 (block f hf).2.2
    have supp (p) (hp : p ∈ B f) := support p (mem_biUnion.mpr ⟨f,hf,hp⟩)
    let T := (B f).biUnion S
    let U : Finset W := univ.filter fun a => a.val ∈ T
    have size : U.card ≤ 16 := by
      calc
        _ ≤ T.card := card_le_card_of_injOn Subtype.val (fun a ha => (mem_filter.mp ha).2)
          (fun _ _ _ _ h => Subtype.ext h)
        _ ≤ ∑ p ∈ B f, (S p).card := card_biUnion_le
        _ ≤ ∑ _p ∈ B f, 4 := sum_le_sum fun p hp => (supp p hp).2.2
        _ = 16 := by simp [(block f hf).2.1]
    let want (a : W) : Fin 4 := if h : ∃ i, a.val ∈ S (v i) then h.choose else 0
    have fixed (i : Fin 4) (a : W) (ha : a.val ∈ S (v i)) : want a = i := by
      have h : ∃ j, a.val ∈ S (v j) := ⟨i,ha⟩
      simp only [want,dif_pos h]
      by_contra ne
      exact hclean ⟨v h.choose,(hv _).1,v i,(hv _).1,fun e => ne (inj e),
        a.val,mem_inter.mpr ⟨h.choose_spec,ha⟩⟩
    have includeColors : (univ.filter fun c : W → Fin 4 => ∀ a ∈ U, c a = want a)
        ⊆ C.filter (hit f) := by
      intro c hc
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro i
      have colors (a : α) (ha : a ∈ S (v i)) : extend c a = i := by
        have hw : a ∈ W := (supp _ (hv i).1).2.1 ha
        let z : W := ⟨a,hw⟩
        have hz : z ∈ U := mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨v i,(hv i).1,ha⟩⟩
        exact (show extend c a = c z by simp [extend,hw,z]).trans
          (((mem_filter.mp hc).2 z hz).trans (fixed i z ha))
      have hs := (supp _ (hv i).1).1
      exact ⟨v i,(hv i).1,by simpa [inheritColor,hs] using colors hs.choose hs.choose_spec,
        (hv i).2,colors⟩
    have count := coloring_cost W U want size
    have subCount := Nat.mul_le_mul_left (4 ^ 16) (card_le_card includeColors)
    change Fintype.card (W → Fin 4) ≤ _ at count
    rw [show C.card = Fintype.card (W → Fin 4) from card_univ]
    exact count.trans subCount
  have dbl := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := clean) (t := C) hit
  change (∑ f ∈ clean, (C.filter (hit f)).card) =
    ∑ c ∈ C, (clean.filter fun f => hit f c).card at dbl
  have total := sum_le_sum freq
  rw [← mul_sum,dbl,mul_sum] at total
  have avg : ∃ c ∈ C, clean.card ≤ 4 ^ 16 * (clean.filter fun f => hit f c).card := by
    by_contra! h
    have strict := sum_lt_sum_of_nonempty (s := C) (by exact univ_nonempty) h
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at total strict
    rw [Nat.mul_comm clean.card C.card] at total
    omega
  obtain ⟨c,_,hc⟩ := avg
  have partition := card_filter_add_card_filter_not (s := G) clash
  change (G.filter clash).card ≤ _ at loss
  change (G.filter clash).card + clean.card = G.card at partition
  exact ⟨extend c, inheritColor c, clean.filter fun f => hit f c,
    (filter_subset ..).trans (filter_subset ..),by omega,fun _ hf => (mem_filter.mp hf).2⟩
