import AlignedCapture
import Green

/-!
# Actual marked lines give the table of concurrent joins
-/
namespace OrchardRoots.Motion
open Finset Green69 OMA.R_Green69_green_69_R1_H2_R1
open scoped Classical
noncomputable section

abbrev Line := AffineSubspace ℝ P
abbrev Marks := Line → Fin 3 → P

def Marked (A : Finset P) (T : Finset Line) (p : Marks) :=
  ∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
    L = line[ℝ, p L 0, p L 1]

lemma capped_of_green {A : Finset P} {k : ℕ} (cap : AtMostOnLine k A) : Capped A k := by
  intro T sub p v col
  apply cap T sub
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p,v,fun x hx => ?_⟩
  obtain ⟨t,h⟩ := col x hx
  exact ⟨t,by rw [h]; change p+t • v = t • v + p; abel⟩

lemma affine_mem (p q : P) (t : ℝ) : p + t • (q-p) ∈ line[ℝ,p,q] := by
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,?_⟩
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add]
  abel

lemma coefficient {x z y : P} (hx : x ≠ y) (hz : z ≠ y) (h : y ∈ line[ℝ,z,x]) :
    ∃ s : ℝ, s ≠ 0 ∧ 1-s ≠ 0 ∧
      x-y = (1-s) • (x-z) ∧ z-y = (-s) • (x-z) := by
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add] at hx hz ⊢
  refine ⟨t,?_,?_,by module,by module⟩
  · rintro rfl
    exact hz (by module)
  intro e
  rw [← sub_eq_zero.mp e] at hx
  exact hx (by module)

variable {A : Finset P} {T S : Finset Line} {p : Marks} {j : Fin 3}

lemma Marked.through (marks : Marked A T p) {L : Line} (h : L ∈ T)
    {x y : P} (a : x ∈ L) (b : y ∈ L) (ne : x ≠ y) :
    line[ℝ,x,y] = L := by
  have e := (marks L h).2.2
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne (e.le a) (e.le b) ne).trans e.symm

lemma Marked.fan (marks : Marked A T p) {L R : Line} (hl : L ∈ T) (hr : R ∈ T) (ne : L ≠ R)
    {x z y : P} (xl : x ∈ L) (yl : y ∈ L) (zr : z ∈ R) (yr : y ∈ R)
    (nx : y ≠ x) (nz : y ≠ z) : wedge (x-y) (z-y) ≠ 0 := by
  intro zero
  have det : wedge (y-z) (x-z) = 0 := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at zero ⊢
    linear_combination zero
  obtain ⟨t,h⟩ := det_line nx det
  have zl : z ∈ L := by
    rw [← marks.through hl yl xl nx,h]
    exact affine_mem y x t
  exact ne ((marks.through hl yl zl nz).symm.trans (marks.through hr yr zr nz))

def parallelLists (T S : Finset Line) (p : Marks) (j : Fin 3) (f : Line → Line) :=
  (∀ a ∈ S, f a ∈ T ∧ p (f a) j = p a j) ∧
  ∀ i, ∀ a ∈ S, ∀ b ∈ S, p (f a) i = p (f b) i ↔ p a i = p b i

lemma joins_to_table {ι : Type} (slot : ι) (marks : Marked A T p) (st : S ⊆ T)
    (f : ι → Line → Line) (valid : ∀ i, parallelLists T S p j (f i))
    (apart : ∀ a ∈ S, Function.Injective (fun i => f i a)) :
    ∃ (x z : Line → ι → P) (y : Line → P) (s : Line → ι → ℝ), Table A S x z y s := by
  let x := fun a i => p (f i a) (j+1)
  let z := fun a i => p (f i a) (j+1+1)
  let y := fun a => p a j
  have jay : j ≠ j+1 := by fin_cases j <;> decide
  have jay' : j ≠ j+1+1 := by fin_cases j <;> decide
  have diff : j+1+1 ≠ j+1 := by fin_cases j <;> decide
  have data (a : Line) (ha : a ∈ S) (i : ι) :
      f i a ∈ T ∧ x a i ∈ A ∧ z a i ∈ A ∧ x a i ∈ f i a ∧ z a i ∈ f i a ∧
        y a ∈ f i a ∧ y a ≠ x a i ∧ y a ≠ z a i ∧ z a i ≠ x a i := by
    obtain ⟨h,e⟩ := (valid i).1 a ha
    obtain ⟨inj,mem,_⟩ := marks _ h
    unfold y
    rw [← e]
    exact ⟨h,(mem _).1,(mem _).1,(mem _).2,(mem _).2,(mem _).2,
      inj.ne jay,inj.ne jay',inj.ne diff⟩
  have coef (a : Line) (ha : a ∈ S) (i : ι) :
      ∃ t : ℝ, t ≠ 0 ∧ 1-t ≠ 0 ∧ x a i-y a = (1-t) • (x a i-z a i) ∧
        z a i-y a = (-t) • (x a i-z a i) := by
    obtain ⟨h,_,_,xl,zl,yl,nx,nz,n⟩ := data a ha i
    exact coefficient nx.symm nz.symm (by rw [marks.through h zl xl n]; exact yl)
  choose! s hs using coef
  refine ⟨x,z,y,s,fun a ha i => (data a ha i).2.1,fun a ha i => (data a ha i).2.2.1,
    fun a ha => ((marks a (st ha)).2.1 j).1,?_,?_,?_,?_,?_⟩
  · intro a ha
    refine ⟨fun i => (hs a ha i).2.2,fun i => (hs a ha i).1,fun i => (hs a ha i).2.1,?_⟩
    intro i l il
    obtain ⟨hi,_,_,xi,_,yi,ni,_⟩ := data a ha i
    obtain ⟨hl,_,_,xl,_,yl,nl,_⟩ := data a ha l
    exact marks.fan hi hl ((apart a ha).ne il) xi yi xl yl ni nl
  · intro a ha b hb i e
    exact funext fun l => ((valid l).2 _ a ha b hb).mpr (((valid i).2 _ a ha b hb).mp e)
  · intro a ha b hb i e
    exact funext fun l => ((valid l).2 _ a ha b hb).mpr (((valid i).2 _ a ha b hb).mp e)
  · intro a ha b hb ex ez
    exact marked_pair_unique marks (j+1) a (st ha) b (st hb)
      (((valid slot).2 _ a ha b hb).mp (congrFun ex slot))
      (((valid slot).2 _ a ha b hb).mp (congrFun ez slot))
  intro a ha b hb ex ey
  exact marked_pair_unique marks j a (st ha) b (st hb) ey
    (((valid slot).2 _ a ha b hb).mp (congrFun ex slot))

end
end OrchardRoots.Motion
