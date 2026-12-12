import Homothety
import Mathlib.Data.Fintype.BigOperators

/-!
# Parameter lines force growth of homothety quotients

The proof uses a commutator and a simultaneous pigeonhole on several
integer multiples. All bounds are independent of the ambient dimension.
-/

namespace OrchardRoots.Homot
open Finset Products
open scoped Pointwise Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
noncomputable section

def vectors (D : Finset (Homot V)) := ((D^2).filter fun g => g.scale = 1).image offset

lemma mem_vectors {D : Finset (Homot V)} {v : V} :
    v ∈ vectors D ↔ trans v ∈ D^2 := by
  constructor
  · intro h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    obtain ⟨u,s⟩ := mem_filter.mp hg
    rwa [show trans g.offset = g by ext <;> simp [s]]
  · intro h
    exact mem_image.mpr ⟨trans v,mem_filter.mpr ⟨h,rfl⟩,rfl⟩

lemma scale_fibers (D : Finset (Homot V)) (symm : ∀ d ∈ D, d⁻¹ ∈ D) :
    D.card ≤ (vectors D).card * (D.image scale).card := by
  apply card_le_mul_card_image
  intro a ha
  obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
  refine card_le_card_of_injOn (fun h => (h*g⁻¹).offset) ?_ ?_
  · intro h hh
    obtain ⟨hd,eq⟩ := mem_filter.mp hh
    exact mem_image.mpr ⟨h*g⁻¹,mem_filter.mpr ⟨by rw [sq]; exact mul_mem_mul hd (symm g hg),
      by simp [eq,g.nz]⟩,rfl⟩
  · intro u hu v hv h
    apply mul_right_cancel (b := g⁻¹)
    refine Homot.ext ?_ h
    rw [mul_scale,mul_scale,(mem_filter.mp hu).2,(mem_filter.mp hv).2]

lemma commute_line {g : Homot V} (s : g.scale ≠ 1)
    {D : Finset (Homot V)} (comm : ∀ h ∈ D, g*h = h*g) : OnLine D := by
  refine ⟨1,1,0,(g.scale-1)⁻¹ • g.offset,?_⟩
  intro h hh
  have c := congrArg offset (comm h hh)
  rw [mul_offset,mul_offset] at c
  have e : (g.scale-1) • h.offset = (h.scale-1) • g.offset := by
    rw [sub_smul,sub_smul,one_smul,one_smul]
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm] using c
  refine ⟨h.scale-1,by ring,?_⟩
  rw [zero_add,← mul_smul,mul_comm, mul_smul,← e,← mul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr s),one_smul]

/-- If two elements do not commute, their commutator is a nonzero translation. -/
lemma comm_shift {D : Finset (Homot V)} (symm : ∀ d ∈ D, d⁻¹ ∈ D)
    {g h : Homot V} (hg : g ∈ D) (hh : h ∈ D) (nc : g*h ≠ h*g) :
    ∃ v : V, v ≠ 0 ∧ trans v ∈ D^4 := by
  let t := g*h*(g⁻¹*h⁻¹)
  have s : t.scale = 1 := by
    simp only [t,mul_scale,inv_scale]
    rw [mul_mul_mul_comm,mul_inv_cancel₀ g.nz,mul_inv_cancel₀ h.nz,mul_one]
  have e : trans t.offset = t := Homot.ext s.symm rfl
  refine ⟨t.offset,?_,?_⟩
  · intro z
    rw [z,trans_zero] at e
    apply nc
    have w := congrArg (fun u => u*(h*g)) e.symm
    dsimp [t] at w
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using w
  · rw [e,show 4=2+2 by decide,pow_add,sq]
    exact mul_mem_mul (mul_mem_mul hg hh) (mul_mem_mul (symm g hg) (symm h hh))

lemma many_translations (D : Finset (Homot V)) (one : 1 ∈ D) (symm : ∀ d ∈ D, d⁻¹ ∈ D)
    {k : ℕ} (cap : Thin (D^6) k) :
    D.card ≤ (k+1)*(vectors D).card := by
  have vs : 1 ≤ (vectors D).card := card_pos.mpr ⟨0,mem_vectors.mpr (by
    rw [trans_zero,sq]
    simpa using mul_mem_mul one one)⟩
  by_cases ab : ∀ g ∈ D, ∀ h ∈ D, g*h = h*g
  · by_cases id : ∀ g ∈ D, g.scale = 1
    · have s : D.image scale ⊆ {1} := by
        intro t ht
        obtain ⟨h,hh,rfl⟩ := mem_image.mp ht
        exact mem_singleton.mpr (id h hh)
      have hs := (card_le_card s).trans_eq (card_singleton _)
      rw [mul_comm]
      exact (scale_fibers D symm).trans (Nat.mul_le_mul_left _ (hs.trans (by omega)))
    · push Not at id
      obtain ⟨g,hg,s⟩ := id
      have sub : D ⊆ D^6 := by
        simpa using pow_subset_pow (Subset.refl D) one (show 1 ≤ 6 by decide)
      exact (cap D sub (commute_line s (ab g hg))).trans
        ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ vs))
  push Not at ab
  obtain ⟨g,hg,h,hh,nc⟩ := ab
  obtain ⟨v,nz,vt⟩ := comm_shift symm hg hh nc
  let L := (D.image scale).image fun a => trans (a • v)
  have sub : L ⊆ D^6 := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    rw [← conjugate,show 6=1+4+1 by decide,pow_add,pow_add,pow_one]
    exact mul_mem_mul (mul_mem_mul hx vt) (symm x hx)
  have col : OnLine L := by
    refine ⟨1,0,0,v,?_⟩
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact ⟨a,by simp,by simp⟩
  have inj : Function.Injective (fun a : ℝ => trans (a • v)) := by
    intro a b e
    have w : (a-b) • v = 0 := (sub_smul a b v).trans
      (sub_eq_zero.mpr (congrArg offset e))
    exact sub_eq_zero.mp ((smul_eq_zero.mp w).resolve_right nz)
  have sz : (D.image scale).card ≤ k :=
    (card_image_of_injective _ inj).symm.trans_le (cap L sub col)
  rw [mul_comm]
  exact (scale_fibers D symm).trans (Nat.mul_le_mul_left _ (sz.trans (Nat.le_succ _)))

/-- A collision in all the lists of multiples produces many collinear parameters. -/
lemma forbid_progression {D : Finset (Homot V)} {k L : ℕ} (lt : k < L)
    (cap : Thin (D^4) k) {v : V}
    (prog : ∀ i : Fin L, trans ((i.val : ℝ) • v) ∈ D^4) : v = 0 := by
  by_contra nv
  let f := fun i : Fin L => trans ((i.val : ℝ) • v)
  have inj : Function.Injective f := by
    intro i j h
    have w : ((i.val : ℝ)-j.val) • v = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr (congrArg offset h)
    have e := sub_eq_zero.mp ((smul_eq_zero.mp w).resolve_right nv)
    exact Fin.ext (Nat.cast_injective (R := ℝ) e)
  have card : (univ.image f).card ≤ k := by
    refine cap _ (image_subset_iff.mpr fun i _ => prog i) ⟨1,0,0,v,?_⟩
    intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact ⟨i.val,by simp [f],by simp [f]⟩
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at card
  exact (not_le.mpr lt) card

lemma inv_vector {D : Finset (Homot V)} (symm : ∀ d ∈ D, d⁻¹ ∈ D) {v : V}
    (hv : v ∈ vectors D) : (trans v)⁻¹ ∈ D^2 := by
  have h := mem_vectors.mp hv
  rw [sq] at h ⊢
  obtain ⟨g,hg,b,hb,e⟩ := mem_mul.mp h
  rw [← e,mul_inv_rev]
  exact mul_mem_mul (symm _ hb) (symm _ hg)

/-- Translate by several multiples at once. Multiples up to L cost only
a controlled factor in the ambient power set. A collision would already
put L points of a single line into the fourth power. -/
theorem vector_bound {D : Finset (Homot V)} (one : 1 ∈ D) (symm : ∀ d ∈ D, d⁻¹ ∈ D)
    {k L : ℕ} (lt : k < L) (cap : Thin (D^4) k) :
    (vectors D).card^(L+1) ≤ (D^(2*L)).card^L := by
  let Z := vectors D
  let U := Fintype.piFinset fun _ : Fin L => Z
  let W := Fintype.piFinset fun _ : Fin L => D^(2*L)
  let f := fun (a : V × (Fin L → V)) (i : Fin L) => (trans a.1)^i.val * trans (a.2 i)
  have maps : Set.MapsTo f (↑(Z ×ˢ U)) (↑W) := by
    intro a ha
    obtain ⟨ax,ay⟩ := mem_product.mp ha
    apply Fintype.mem_piFinset.mpr
    intro i
    have bound : D^(2*(i.val+1)) ⊆ D^(2*L) :=
      pow_subset_pow (Subset.refl _) one (Nat.mul_le_mul_left 2 i.isLt)
    apply bound
    rw [pow_mul,pow_succ]
    exact mul_mem_mul (pow_mem_pow (mem_vectors.mp ax))
      (mem_vectors.mp (Fintype.mem_piFinset.mp ay i))
  have inj : Set.InjOn f (↑(Z ×ˢ U)) := by
    rintro ⟨x,y⟩ hx ⟨u,w⟩ hu e
    have first : x = u := by
      apply sub_eq_zero.mp
      apply forbid_progression lt cap
      intro i
      have a := congrFun e i
      change (trans x)^i.val * trans (y i) = (trans u)^i.val * trans (w i) at a
      rw [trans_pow,trans_pow,trans_mul,trans_mul] at a
      have b : (i.val : ℝ) • x + y i = (i.val : ℝ) • u + w i := congrArg offset a
      have eq : (i.val : ℝ) • (x-u) = w i + -y i := by
        rw [smul_sub,← sub_eq_add_neg]
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [b,add_comm])
      have e' : trans ((i.val : ℝ) • (x-u)) = trans (w i) * (trans (y i))⁻¹ := by
        rw [trans_inv,trans_mul,eq]
      rw [e',show 4=2+2 by decide,pow_add]
      exact mul_mem_mul (mem_vectors.mp (Fintype.mem_piFinset.mp (mem_product.mp hu).2 i))
        (inv_vector symm (Fintype.mem_piFinset.mp (mem_product.mp hx).2 i))
    subst u
    have second : y = w := by
      funext i
      have a : (trans x)^i.val * trans (y i) = (trans x)^i.val * trans (w i) := congrFun e i
      exact congrArg offset (mul_left_cancel a)
    rw [second]
  have sz := card_le_card_of_injOn f maps inj
  rw [card_product,Fintype.card_piFinset_const,Fintype.card_piFinset_const] at sz
  rw [pow_succ,mul_comm]
  exact sz

def homotLimit (k K : ℕ) :=
  let L := k*bound K 4 + 1
  (2*K*(k*bound K 6+1))^(L+1) * (bound K (2*L))^L

/-- Quantitative growth for quotients of homotheties with capped parameters.
The cap is imposed on the inverses to simplify the counting of products. -/
theorem small_quotient {A : Finset (Homot V)} {k K : ℕ} (hk : 0 < K)
    (cap : Thin A⁻¹ k) (small : (A*A⁻¹).card ≤ K*A.card) :
    A.card ≤ homotLimit k K := by
  rcases A.eq_empty_or_nonempty with e|ha
  · simp [e]
  let D := frequent A (2*K)
  have one : 1 ∈ D := one_mem_frequent ha (by positivity)
  have symm : ∀ d ∈ D, d⁻¹ ∈ D := fun _ h => inv_mem_frequent h
  have thin (m : ℕ) : Thin (D^m) (k*bound K m) :=
    thin_of_small ha cap (right_growth A ha small m)
  let L := k*bound K 4 + 1
  let M := 2*K*(k*bound K 6+1)
  have size : A.card ≤ M*(vectors D).card := by
    rw [show M = 2*K*(k*bound K 6+1) from rfl,mul_assoc]
    exact (card_frequent A ha small).trans
      (Nat.mul_le_mul_left _ (many_translations D one symm (thin 6)))
  have v := vector_bound one symm (show k*bound K 4 < L from Nat.lt_succ_self _) (thin 4)
  have g : (D^(2*L)).card ≤ bound K (2*L)*A.card :=
    (card_le_card_mul_left ha).trans (right_growth A ha small _)
  have pos := ha.card_pos
  apply Nat.le_of_mul_le_mul_right (c := A.card^L) _ (by positivity)
  calc
    _ = A.card^(L+1) := by rw [pow_succ A.card L,mul_comm]
    _ ≤ (M*(vectors D).card)^(L+1) := Nat.pow_le_pow_left size _
    _ = M^(L+1)*(vectors D).card^(L+1) := mul_pow ..
    _ ≤ M^(L+1)*(bound K (2*L)*A.card)^L :=
      Nat.mul_le_mul_left _ (v.trans (Nat.pow_le_pow_left g _))
    _ = _ := by
      change _ = (M^(L+1)*(bound K (2*L))^L)*A.card^L
      rw [mul_pow (bound ..),mul_assoc]

end
end OrchardRoots.Homot
