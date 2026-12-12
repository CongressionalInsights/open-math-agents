import RoomCapture

/-!
# A slot usable simultaneously at three nonpivot marks
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I ι J : Type} {A : Finset P} {S T U : Finset I}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {i j l : ι}
  {K k D L n : ℕ}

def Straight (x : ι → P) (i j l : ι) :=
  wedge (x i-x l) (x j-x l) = 0

def Nearly (x : ι → P) (e : Finset ι) :=
  ∀ i ∉ e, ∀ j ∉ e, ∀ l ∉ e, Straight x i j l

def Usable (x : ι → P) (i : ι) :=
  Room x ∨ ∃ e : Finset ι, e.card ≤ 2 ∧ i ∉ e ∧ Nearly x e

lemma straight_on {x : ι → P} {a b : P} (d : a ≠ b)
    (hx : wedge (a-x i) (b-x i) = 0) (hy : wedge (a-x j) (b-x j) = 0)
    (hz : wedge (a-x l) (b-x l) = 0) : Straight x i j l := by
  obtain ⟨r,hr⟩ := det_line d hx
  obtain ⟨t,ht⟩ := det_line d hy
  obtain ⟨u,hu⟩ := det_line d hz
  rw [Straight,hr,ht,hu]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  ring

variable [Fintype ι]

lemma all_but_two {x : ι → P} (c : 7 ≤ Fintype.card ι) (inj : Function.Injective x) :
    ∃ e : Finset ι, e.card ≤ 2 ∧ ∀ i ∉ e, Usable x i := by
  by_cases room : Room x
  · exact ⟨∅,by simp,fun _ _ => Or.inl room⟩
  suffices ∃ i j, i ≠ j ∧ (univ.filter fun h => value (sec x i j) (x h) ≠ 0).card ≤ 2 by
    obtain ⟨i,j,ne,b⟩ := this
    let e := univ.filter fun h => value (sec x i j) (x h) ≠ 0
    have on (a) (h : a ∉ e) : wedge (x i-x a) (x j-x a) = 0 := by
      simpa only [e,mem_filter,mem_univ,true_and,not_not,sec,edge_value] using h
    exact ⟨e,b,fun k hk => Or.inr ⟨e,b,hk,fun _ hp _ hq _ hr =>
      straight_on (inj.ne ne) (on _ hp) (on _ hq) (on _ hr)⟩⟩
  by_contra! e
  apply room
  constructor
  · obtain ⟨i,j,a,b,_,_,_,_,ij,ia,ib,ja,jb,ab⟩ := three_lt_card_iff.mp
      (show 3 < (univ : Finset ι).card by rw [card_univ];omega)
    exact ⟨i,j,a,b,ij,ia,ib,ja,jb,ab⟩
  intro i j ij
  obtain ⟨a,b,d,u,v,w,p,q,r⟩ := two_lt_card_iff.mp (e i j ij)
  exact ⟨a,b,d,p,q,r,(mem_filter.mp u).2,(mem_filter.mp v).2,(mem_filter.mp w).2⟩

lemma shared_slot {a b c : ι → P} (m : 7 ≤ Fintype.card ι) (ai : Function.Injective a)
    (bi : Function.Injective b) (ci : Function.Injective c) :
    ∃ i, Usable a i ∧ Usable b i ∧ Usable c i := by
  obtain ⟨A,na,ha⟩ := all_but_two m ai
  obtain ⟨B,nb,hb⟩ := all_but_two m bi
  obtain ⟨C,nc,hc⟩ := all_but_two m ci
  obtain ⟨i,_,h⟩ := exists_mem_notMem_of_card_lt_card
    (show (A ∪ B ∪ C).card < (univ : Finset ι).card by
      rw [card_univ]; have := card_union_le A B;have := card_union_le (A ∪ B) C;omega)
  simp only [mem_union,not_or] at h
  exact ⟨i,ha i h.1.1,hb i h.1.2,hc i h.2⟩

lemma paired_slots {a b : ι → P} (m : 7 ≤ Fintype.card ι) (x : Usable a i)
    (z : Usable b i) (p : ¬Room a) (q : ¬Room b) :
    ∃ j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ Straight a i j l ∧ Straight b i j l := by
  obtain ⟨A,na,ia,ha⟩ := x.resolve_left p
  obtain ⟨B,nb,ib,hb⟩ := z.resolve_left q
  let T := univ \ insert i (A ∪ B)
  have big : 1 < T.card := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have := card_insert_le i (A ∪ B)
    have := card_union_le A B
    omega
  obtain ⟨j,hj,l,hl,jl⟩ := one_lt_card.mp big
  simp only [T,mem_sdiff,mem_univ,true_and,mem_insert,mem_union,not_or] at hj hl
  exact ⟨j,l,Ne.symm hj.1,Ne.symm hl.1,jl,ha i ia j hj.2.1 l hl.2.1,hb i ib j hj.2.2 l hl.2.2⟩

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.shared_slot
#print axioms OrchardRoots.Track.paired_slots
