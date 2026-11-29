import Mathlib
import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2

/-! Anchoring four roles on the same input carriers. The witnesses for later
pins can be taken from the previously retained family. -/
namespace PinnedCarriers
open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open SimpleGraph.TripartiteFromTriangles.Graph
open scoped Classical

variable {I V : Type*}

def PairUnique (F : Finset I) (a b : I → V) : Prop :=
  ∀ i ∈ F, ∀ j ∈ F, a i = a j → b i = b j → i = j

theorem PairUnique.mono {F S : Finset I} {a b : I → V} (h : PairUnique F a b) (hs : S ⊆ F) :
    PairUnique S a b := fun i hi j hj => h i (hs hi) j (hs hj)

theorem PairUnique.swap {F : Finset I} {a b : I → V} (h : PairUnique F a b) :
    PairUnique F b a := fun i hi j hj hb ha => h i hi j hj ha hb

def Link (F : Finset I) (a c : I → V) (x z : V) : Prop := ∃ i ∈ F, a i = x ∧ c i = z

theorem Link.mono {S F : Finset I} {a c : I → V} {x z : V} (h : Link S a c x z)
    (hs : S ⊆ F) : Link F a c x z := by
  obtain ⟨i,hi,ha,hc⟩ := h
  exact ⟨i,hs hi,ha,hc⟩

noncomputable def rate (δ : ℝ) := triangleRemovalBound (δ/9)

theorem rate_pos {δ : ℝ} (h : 0 < δ) : 0 < rate δ := triangleRemovalBound_pos (by positivity)

variable [DecidableEq V] [Fintype V]

private theorem pin (F : Finset I) (a b c : I → V) (δ : ℝ)
    (hn : 0 < Fintype.card V) (hd : 0 < δ)
    (hm : δ*(Fintype.card V : ℝ)^2 ≤ F.card)
    (hab : PairUnique F a b) (hac : PairUnique F a c) (hbc : PairUnique F b c) :
    ∃ z ∈ F.image c, ∃ S ⊆ F, rate δ*(Fintype.card V : ℝ)^2 ≤ S.card ∧
      ∀ i ∈ S, Link F a c (a i) z ∧ Link F b c (b i) z := by
  classical
  let t := F.image fun i => (a i, b i, c i)
  have mt (x y z : V) : (x,y,z) ∈ t ↔ ∃ i ∈ F, a i = x ∧ b i = y ∧ c i = z := by
    simp [t, Prod.mk.injEq]
  have ht : t.card = F.card := Finset.card_image_of_injOn (by
    intro i hi j hj eq
    exact hab i hi j hj (congrArg Prod.fst eq) (congrArg (fun q : V × V × V => q.2.1) eq))
  have : ExplicitDisjoint t := by
    constructor
    · intro x x' y z hu hv
      obtain ⟨i,hi,ha,hb,hc⟩ := (mt ..).mp hu
      obtain ⟨j,hj,ha',hb',hc'⟩ := (mt ..).mp hv
      have hij := hbc i hi j hj (hb.trans hb'.symm) (hc.trans hc'.symm)
      subst j; exact ha.symm.trans ha'
    · intro x y y' z hu hv
      obtain ⟨i,hi,ha,hb,hc⟩ := (mt ..).mp hu
      obtain ⟨j,hj,ha',hb',hc'⟩ := (mt ..).mp hv
      have hij := hac i hi j hj (ha.trans ha'.symm) (hc.trans hc'.symm)
      subst j; exact hb.symm.trans hb'
    · intro x y z z' hu hv
      obtain ⟨i,hi,ha,hb,hc⟩ := (mt ..).mp hu
      obtain ⟨j,hj,ha',hb',hc'⟩ := (mt ..).mp hv
      have hij := hab i hi j hj (ha.trans ha'.symm) (hb.trans hb'.symm)
      subst j; exact hc.symm.trans hc'
  have far := farFromTriangleFree t (ε := δ/9) (by rw [ht]; push_cast; nlinarith)
  let S (z : V) := F.filter fun i => Link F a c (a i) z ∧ Link F b c (b i) z
  let certs := (F.image c).biUnion fun z => (S z).image fun i => toTriangle (a i,b i,z)
  have cover : (graph t).cliqueFinset 3 ⊆ certs := by
    intro K hK
    obtain ⟨u,v,w,huv,huw,hvw,heq⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hK)
    obtain ⟨x,y,z,hxyz,hxy,hxz,hyz⟩ := graph_triple huv huw hvw
    obtain ⟨_,hu⟩ := in₀₁_iff.mp hxy
    obtain ⟨_,hv⟩ := in₀₂_iff.mp hxz
    obtain ⟨_,hw⟩ := in₁₂_iff.mp hyz
    obtain ⟨i,hi,hix,hiy,_⟩ := (mt ..).mp hu
    obtain ⟨j,hj,hjx,_,hjz⟩ := (mt ..).mp hv
    obtain ⟨k,hk,_,hky,hkz⟩ := (mt ..).mp hw
    apply mem_biUnion.mpr
    refine ⟨z, mem_image.mpr ⟨j,hj,hjz⟩, mem_image.mpr ⟨i,?_,?_⟩⟩
    · exact mem_filter.mpr ⟨hi,⟨j,hj,hjx.trans hix.symm,hjz⟩,⟨k,hk,hky.trans hiy.symm,hkz⟩⟩
    · rw [hix,hiy]; exact hxyz.trans heq.symm
  have upper : ((graph t).cliqueFinset 3).card ≤ ∑ z ∈ F.image c, (S z).card :=
    (card_le_card cover).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => card_image_le))
  have hmass := far.le_card_cliqueFinset
  simp only [Fintype.card_sum, Nat.cast_add] at hmass
  have hr := rate_pos hd
  let n : ℝ := Fintype.card V
  change rate δ * (n + (n + n))^3 ≤ _ at hmass
  have upper' : (((graph t).cliqueFinset 3).card : ℝ) ≤ ∑ z ∈ F.image c, ((S z).card : ℝ) := by
    exact_mod_cast upper
  obtain ⟨z,hz,hs⟩ : ∃ z ∈ F.image c, rate δ*n^2 ≤ ((S z).card : ℝ) := by
    by_contra! h
    have hsum := Finset.sum_le_sum fun z (hz : z ∈ F.image c) => (h z hz).le
    simp only [Finset.sum_const,nsmul_eq_mul] at hsum
    have hZ : ((F.image c).card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Finset.card_le_univ (F.image c)
    have hn' : 0 < n := by dsimp [n]; exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right hZ (show 0 ≤ rate δ*n^2 by positivity),
      show 0 < rate δ*n^3 by positivity]
  exact ⟨z,hz,S z,filter_subset ..,hs,fun i hi => (mem_filter.mp hi).2⟩


/-- A two-pencil intersection contains both prescribed endpoints. The second
anchor is witnessed using only carriers retained after fixing the first. -/
private theorem two_pins (F : Finset I) (a b c d : I → V) (δ : ℝ)
    (hn : 0 < Fintype.card V) (hd : 0 < δ)
    (hm : δ*(Fintype.card V : ℝ)^2 ≤ F.card)
    (hab : PairUnique F a b) (hac : PairUnique F a c) (hbc : PairUnique F b c)
    (had : PairUnique F a d) (hbd : PairUnique F b d) :
    ∃ p q : V, ∃ S ⊆ F, rate (rate δ)*(Fintype.card V : ℝ)^2 ≤ S.card ∧
      p ∈ F.image c ∧ q ∈ F.image d ∧
      ∀ i ∈ S, (Link F a c (a i) p ∧ Link F b c (b i) p) ∧
        (Link F a d (a i) q ∧ Link F b d (b i) q) := by
  obtain ⟨p,hp,S,hS,hmS,hpS⟩ := pin F a b c δ hn hd hm hab hac hbc
  obtain ⟨q,hq,T,hT,hmT,hqT⟩ := pin S a b d (rate δ) hn (rate_pos hd) hmS
    (hab.mono hS) (had.mono hS) (hbd.mono hS)
  exact ⟨p,q,T,hT.trans hS,hmT,hp,image_subset_image hS hq,
    fun i hi => ⟨hpS i (hT hi),((hqT i hi).1.mono hS),((hqT i hi).2.mono hS)⟩⟩

/-- Four fixed anchors pin all four points of the very same retained original
carriers. All four joins across the two anchor pairs also have witnesses in F. -/
theorem four_pins (F : Finset I) (a b c d : I → V) (δ : ℝ)
    (hn : 0 < Fintype.card V) (hd : 0 < δ)
    (hm : δ*(Fintype.card V : ℝ)^2 ≤ F.card)
    (hab : PairUnique F a b) (hac : PairUnique F a c) (had : PairUnique F a d)
    (hbc : PairUnique F b c) (hbd : PairUnique F b d) (hcd : PairUnique F c d) :
    ∃ p q u v : V, ∃ T ⊆ F, rate (rate (rate (rate δ)))*(Fintype.card V : ℝ)^2 ≤ T.card ∧
      Link F a c u p ∧ Link F a d u q ∧ Link F b c v p ∧ Link F b d v q ∧
      ∀ i ∈ T, (Link F a c (a i) p ∧ Link F b c (b i) p) ∧
        (Link F a d (a i) q ∧ Link F b d (b i) q) ∧
        (Link F c a (c i) u ∧ Link F d a (d i) u) ∧
        (Link F c b (c i) v ∧ Link F d b (d i) v) := by
  obtain ⟨p,q,S,hS,hmS,_,_,hpq⟩ := two_pins F a b c d δ hn hd hm hab hac hbc had hbd
  obtain ⟨u,v,T,hT,hmT,hu,hv,huv⟩ := two_pins S c d a b _ hn (rate_pos (rate_pos hd)) hmS
    (hcd.mono hS) (hac.swap.mono hS) (had.swap.mono hS) (hbc.swap.mono hS) (hbd.swap.mono hS)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  refine ⟨p,q,a i,b j,T,hT.trans hS,hmT,(hpq i hi).1.1,(hpq i hi).2.1,
    (hpq j hj).1.2,(hpq j hj).2.2,?_⟩
  intro e he
  obtain ⟨h₁,h₂⟩ := hpq e (hT he)
  obtain ⟨⟨h₃,h₄⟩,h₅,h₆⟩ := huv e he
  exact ⟨h₁,h₂,⟨h₃.mono hS,h₄.mono hS⟩,⟨h₅.mono hS,h₆.mono hS⟩⟩

/-- A random four-coloring separates four ordered, distinct entries on a
1/256 fraction of the original carriers. -/
private theorem color_roles (F : Finset I) (x : I → Fin 4 → V) (hx : ∀ i ∈ F, Function.Injective (x i)) :
    ∃ f : V → Fin 4, F.card ≤ 256*(F.filter fun i => ∀ k, f (x i k) = k).card := by
  classical
  let good (i : I) (f : V → Fin 4) := ∀ k, f (x i k) = k
  let B : Finset (V → Fin 4) := univ
  have each (i) (hi : i ∈ F) : B.card = 256*(B.filter (good i)).card := by
    let R := univ.image (x i)
    let w (v : V) : Finset (Fin 4) := if v ∈ R then {Function.invFun (x i) v} else univ
    have hR : R.card = 4 := by simp [R,card_image_of_injective _ (hx i hi)]
    have heq : B.filter (good i) = Fintype.piFinset w := by
      ext f
      simp only [B,mem_filter,mem_univ,true_and,Fintype.mem_piFinset,good]
      constructor
      · intro h v
        by_cases hv : v ∈ R
        · obtain ⟨k,_,rfl⟩ := mem_image.mp hv
          simp [w,hv,Function.leftInverse_invFun (hx i hi) k,h k]
        · simp [w,hv]
      · intro h k
        have hv : x i k ∈ R := mem_image_of_mem _ (mem_univ _)
        simpa [w,hv,Function.leftInverse_invFun (hx i hi) k] using h (x i k)
    rw [heq,Fintype.card_piFinset]
    have hsize (v) : (w v).card = if v ∈ R then 1 else 4 := by by_cases h : v ∈ R <;> simp [w,h]
    simp_rw [hsize]
    rw [Finset.prod_ite]
    have hout : (univ.filter fun v => v ∉ R).card + 4 = Fintype.card V := by
      rw [← hR]
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => v ∈ R)
      simpa [Nat.add_comm] using h
    simp only [Finset.prod_const_one,one_mul,Finset.prod_const]
    change Fintype.card (V → Fin 4) = _
    rw [Fintype.card_fun]
    simp only [Fintype.card_fin,← hout,pow_add]
    ring
  by_contra! h
  have hlt : ∑ f ∈ B, 256*(F.filter fun i => good i f).card < ∑ _f ∈ B, F.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => h f
  have dbl := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F) (t := B) good
  change (∑ i ∈ F, (B.filter (good i)).card) = ∑ f ∈ B, (F.filter fun i => good i f).card at dbl
  rw [← Finset.mul_sum,← dbl,Finset.mul_sum] at hlt
  have heq := Finset.sum_congr (s₁ := F) rfl each
  simp only [Finset.sum_const,nsmul_eq_mul] at heq hlt
  change F.card * B.card = _ at heq
  change _ < B.card * F.card at hlt
  rw [mul_comm F.card B.card] at heq
  omega

open EuclideanGeometry

/-- A connector between two distinct marked points belongs to the prescribed
family. This is stronger than membership in the set of all four-rich lines. -/
def Joined (F : Finset (AffineSubspace ℝ ℝ²)) (p q : ℝ²) : Prop :=
  p ≠ q ∧ line[ℝ,p,q] ∈ F

noncomputable def density (δ : ℝ) := rate (rate (rate (rate (δ/256))))

theorem density_pos {δ : ℝ} (hd : 0 < δ) : 0 < density δ :=
  rate_pos (rate_pos (rate_pos (rate_pos (div_pos hd (by norm_num)))))

/-- Geometric specialization for the actual prescribed Lob of #68260:
four distinct marked anchors, their four cross connectors, and eight marked
connectors per retained line. The line count uses the original W. -/
theorem pinned_original (W : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)) (δ : ℝ)
    (hn : 0 < W.card) (hd : 0 < δ) (hm : δ*(W.card : ℝ)^2 ≤ F.card)
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    ∃ anchor : Fin 4 → W, Function.Injective anchor ∧
    (∀ j : Fin 2, ∀ k : Fin 2, Joined F (anchor (Fin.castAdd 2 j)) (anchor (Fin.natAdd 2 k))) ∧
    ∃ T ⊆ F, density δ*(W.card : ℝ)^2 ≤ T.card ∧ ∀ L ∈ T,
      ∃ x : Fin 4 → W, Function.Injective x ∧ (∀ i, (x i : ℝ²) ∈ L) ∧
      (∀ j : Fin 2, ∀ k : Fin 2, Joined F (x (Fin.castAdd 2 j)) (anchor (Fin.natAdd 2 k)) ∧
        Joined F (x (Fin.natAdd 2 k)) (anchor (Fin.castAdd 2 j))) := by
  classical
  have enum (L : F) : ∃ x : Fin 4 → W, Function.Injective x ∧ ∀ i, (x i : ℝ²) ∈ (L : AffineSubspace ℝ ℝ²) := by
    let Z := W.filter fun p => p ∈ (L : AffineSubspace ℝ ℝ²)
    have hZ : Fintype.card Z = 4 := by
      simpa only [Fintype.card_coe] using OMA.R_Erdos101_erdos_101_R7.four_points (hF L L.2)
    let e := (Fintype.equivFinOfCardEq hZ).symm
    exact ⟨fun i => ⟨(e i).1,(mem_filter.mp (e i).2).1⟩,
      fun i j hij => e.injective (Subtype.ext (congrArg (fun z : W => (z : ℝ²)) hij)), fun i => (mem_filter.mp (e i).2).2⟩
  choose x hin hon using enum
  let G : Finset F := univ
  obtain ⟨f,hf⟩ := color_roles G x (fun i _ => hin i)
  let E := G.filter fun L => ∀ k, f (x L k) = k
  have hE : δ/256*(Fintype.card W : ℝ)^2 ≤ E.card := by
    change G.card ≤ 256 * E.card at hf
    have h : (F.card : ℝ) ≤ 256*(E.card : ℝ) := by exact_mod_cast (show F.card ≤ _ by simpa [G] using hf)
    rw [Fintype.card_coe]
    linarith
  let role (k : Fin 4) (L : F) := x L k
  have uniq (i j : Fin 4) (hij : i ≠ j) : PairUnique E (role i) (role j) := by
    intro l hl m hm hi hj
    apply Subtype.ext
    have hne : (x l i : ℝ²) ≠ x l j := fun h => hij (hin l (Subtype.ext h))
    have h₁ := OMA.R_Erdos101_erdos_101_R7.line_through (hF l l.2) (hon l i) (hon l j) hne
    have hi' : (x l i : ℝ²) = x m i := congrArg Subtype.val hi
    have hj' : (x l j : ℝ²) = x m j := congrArg Subtype.val hj
    rw [hi',hj'] at h₁ hne
    exact h₁.symm.trans (OMA.R_Erdos101_erdos_101_R7.line_through (hF m m.2) (hon m i) (hon m j) hne)
  obtain ⟨p,q,u,v,T,hT,hmT,hup,huq,hvp,hvq,hjoins⟩ := four_pins E (role 0) (role 1)
    (role 2) (role 3) (δ/256) (by simpa using hn) (by positivity) hE
    (uniq _ _ (by decide)) (uniq _ _ (by decide)) (uniq _ _ (by decide))
    (uniq _ _ (by decide)) (uniq _ _ (by decide)) (uniq _ _ (by decide))
  have colors {i j : Fin 4} {y z} (h : Link E (role i) (role j) y z) : f y = i ∧ f z = j := by
    obtain ⟨l,hl,rfl,rfl⟩ := h
    exact ⟨(mem_filter.mp hl).2 i,(mem_filter.mp hl).2 j⟩
  have join {i j : Fin 4} (hij : i ≠ j) {y z} (h : Link E (role i) (role j) y z) :
      Joined F (y : ℝ²) z := by
    obtain ⟨l,hl,rfl,rfl⟩ := h
    have hne : (x l i : ℝ²) ≠ x l j := fun h => hij (hin l (Subtype.ext h))
    exact ⟨hne,(OMA.R_Erdos101_erdos_101_R7.line_through (hF l l.2) (hon l i) (hon l j) hne).symm ▸ l.2⟩
  let anchor : Fin 4 → W := ![u,v,p,q]
  have ids (i : Fin 4) : f (anchor i) = i := by
    fin_cases i
    · exact (colors hup).1
    · exact (colors hvp).1
    · exact (colors hup).2
    · exact (colors huq).2
  refine ⟨anchor,fun i j h => (ids i).symm.trans ((congrArg f h).trans (ids j)),?_,
    T.image Subtype.val,?_,?_,?_⟩
  · intro j k
    fin_cases j <;> fin_cases k
    all_goals first | exact join (by decide) hup | exact join (by decide) huq
                    | exact join (by decide) hvp | exact join (by decide) hvq
  · intro L hL
    obtain ⟨i,_,rfl⟩ := mem_image.mp hL
    exact i.2
  · rw [card_image_of_injective _ Subtype.val_injective]
    simpa only [Fintype.card_coe,density] using hmT
  · intro L hL
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hL
    refine ⟨x l,hin l,hon l,?_⟩
    obtain ⟨⟨ac,bc⟩,⟨ad,bd⟩,⟨ca,da⟩,cb,db⟩ := hjoins l hl
    intro j k
    fin_cases j <;> fin_cases k
    · exact ⟨join (by decide) ac, join (by decide) ca⟩
    · exact ⟨join (by decide) ad, join (by decide) da⟩
    · exact ⟨join (by decide) bc, join (by decide) cb⟩
    · exact ⟨join (by decide) bd, join (by decide) db⟩

/-- The connectors are four-rich in W. They need not survive in the
subfamily T on which the ratio is to be captured. -/
def Anchored (W : Finset ℝ²) (T : Finset (AffineSubspace ℝ ℝ²)) : Prop :=
  ∃ F : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ F, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) ∧
    ∃ anchor : Fin 4 → W, Function.Injective anchor ∧
    (∀ j : Fin 2, ∀ k : Fin 2, Joined F (anchor (Fin.castAdd 2 j)) (anchor (Fin.natAdd 2 k))) ∧
    ∀ L ∈ T,
      ∃ x : Fin 4 → W, Function.Injective x ∧ (∀ i, (x i : ℝ²) ∈ L) ∧
      (∀ j : Fin 2, ∀ k : Fin 2, Joined F (x (Fin.castAdd 2 j)) (anchor (Fin.natAdd 2 k)) ∧
        Joined F (x (Fin.natAdd 2 k)) (anchor (Fin.castAdd 2 j)))

/-- The precise quantifiers and output of H2, with the four-anchor
condition added to the prescribed family in its hypotheses. -/
def AnchoredH2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K N : ℕ, ∀ U W : Finset ℝ²,
    N ≤ U.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
    δ * (U.card : ℝ) ≤ W.card → ∀ lam : ℝ, lam ≠ 0 → lam ≠ -1 →
    (∀ f : ℝ² → ℝ, (f = (fun p => p 0) ∨ f = (fun p => p 1) ∨
      f = (fun p => p 0 + p 1) ∨ f = (fun p => p 1 - lam*p 0)) →
      ∃ B : Finset ℝ, δ * (U.card : ℝ) ≤ B.card ∧
        ∀ b ∈ B, 3 ≤ (U.filter (fun p => f p = b)).card) →
    (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
    ∀ Lob : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ)^2 ≤ Lob.card →
    (∀ L ∈ Lob, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q →
        p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ p 0+p 1 ≠ q 0+q 1 ∧ p 1-lam*p 0 ≠ q 1-lam*q 0) →
    Anchored W Lob →
    ∃ (R : Finset ℝ) (P : ℝ → Finset ℝ²) (F : ℝ → Finset (AffineSubspace ℝ ℝ²)),
      (∑ r ∈ R, (P r).card) ≤ K * U.card ∧
      U.card^2 ≤ K * ∑ r ∈ R, (F r).card ∧
      ∀ r ∈ R, P r ⊆ W ∧ F r ⊆ Lob ∧ ∀ L ∈ F r,
        (∃ p ∈ P r, ∃ u ∈ P r, p ≠ u ∧ p ∈ L ∧ u ∈ L) ∧
        ∃ q : Fin 4 → ℝ², (∀ i, q i ∈ W ∧ q i ∈ L) ∧
          Function.Injective (fun i => q i 0) ∧
          (q 3 0-q 2 0)*(q 1 0-q 0 0) = r*((q 3 0-q 0 0)*(q 1 0-q 2 0))

theorem anchored_iff : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2.H2 ↔ AnchoredH2 := by
  constructor
  · intro h δ hd
    obtain ⟨K,N,works⟩ := h δ hd
    exact ⟨K,N,fun U W hN hWU hcap hsize lam h0 h1 hframe hdeg F hF hlines _ =>
      works U W hN hWU hcap hsize lam h0 h1 hframe hdeg F hF hlines⟩
  · intro h δ hd
    let ε := min δ (density δ)
    have he : 0 < ε := lt_min hd (density_pos hd)
    have hed : ε ≤ δ := min_le_left ..
    obtain ⟨K,N,works⟩ := h ε he
    refine ⟨K,max 1 N,?_⟩
    intro U W hN hWU hcap hsize lam h0 h1 hframe hdeg F hF hlines
    have hu : 0 < (U.card : ℝ) := by exact_mod_cast (show 0 < U.card by omega)
    have hw : 0 < W.card := by exact_mod_cast (mul_pos hd hu).trans_le hsize
    obtain ⟨anchor,hi,hcross,T,hT,hn,hp⟩ := pinned_original W F δ hw hd hF
      (fun L hL => (hlines L hL).1)
    have anc : Anchored W T := ⟨F,fun L hL => (hlines L hL).1,anchor,hi,hcross,hp⟩
    obtain ⟨R,P,B,budget,mass,out⟩ := works U W (by omega) hWU hcap
      ((mul_le_mul_of_nonneg_right hed (by positivity)).trans hsize) lam h0 h1
      (fun f hf => by
        obtain ⟨D,hD,hfib⟩ := hframe f hf
        exact ⟨D,(mul_le_mul_of_nonneg_right hed (by positivity)).trans hD,hfib⟩)
      (fun p hp => by
        obtain ⟨D,hD,hl⟩ := hdeg p hp
        exact ⟨D,(mul_le_mul_of_nonneg_right hed (by positivity)).trans hD,hl⟩)
      T ((mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans hn)
      (fun L hL => hlines L (hT hL)) anc
    exact ⟨R,P,B,budget,mass,fun r hr => ⟨(out r hr).1,(out r hr).2.1.trans hT,(out r hr).2.2⟩⟩

end PinnedCarriers
#print axioms PinnedCarriers.four_pins
#print axioms PinnedCarriers.pinned_original
#print axioms PinnedCarriers.anchored_iff
