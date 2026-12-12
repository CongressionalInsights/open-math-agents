import AffineGrowth
import Overlap

/-!
# Sublinearly many rich homotheties for capped sets

A homothety here can have any nonzero multiplier, including 1.
The result applies to real vector spaces of any dimension.
-/
namespace OrchardRoots.Homot
open Finset Products Overlap
open scoped Classical Pointwise

lemma count_inc {I X : Type*} (S : Finset I) (T : Finset X) (r : I → X → Prop) [∀ i x, Decidable (r i x)]
    {n C k : ℕ} (many : ∀ a ∈ S, n ≤ C * (T.filter (r a)).card)
    (few : ∀ x ∈ T, (S.filter fun a => r a x).card ≤ k) :
    n*S.card ≤ C*(T.card*k) := by
  have cnt : (∑ a ∈ S, (T.filter (r a)).card) =
      ∑ x ∈ T, (S.filter fun a => r a x).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := T) r
  calc
    _ = ∑ _ ∈ S, n := by rw [sum_const,Nat.nsmul_eq_mul,mul_comm]
    _ ≤ _ := sum_le_sum many
    _ = C * ∑ x ∈ T, (S.filter fun a => r a x).card := by rw [← mul_sum,cnt]
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum few)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
noncomputable section

def hits (P Q : Finset V) (g : Homot V) := P.filter fun x => g.atPoint x ∈ Q
def Rich (P Q : Finset V) (n C : ℕ) (g : Homot V) := n ≤ C*(hits P Q g).card

lemma rich_inv {P Q : Finset V} {n C : ℕ} {g : Homot V} (h : Rich P Q n C g) :
    Rich Q P n C g⁻¹ := by
  unfold Rich at *
  refine h.trans (Nat.mul_le_mul_left C (card_le_card_of_injOn g.atPoint ?_
    g.at_injective.injOn))
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨b,by simpa using a⟩

lemma cap_image {P : Finset V} {k : ℕ} (cap : Capped P k) {I : Type*}
    (S : Finset I) (f : I → V) (inj : Set.InjOn f (↑S)) (sub : ∀ i ∈ S, f i ∈ P)
    (p v : V) (col : ∀ i ∈ S, ∃ t : ℝ, f i = p + t • v) :
    S.card ≤ k := by
  rw [← card_image_of_injOn inj]
  refine cap _ (image_subset_iff.mpr sub) p v ?_
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact col i hi

/-- Two matches of the same map determine parallel ordered segments.
A fixed first image therefore allows at most k second images. -/
theorem linear_bound {P Q : Finset V} {k n C : ℕ} (pn : P.card ≤ n)
    (qn : Q.card ≤ n) (cap : Capped Q k) (hn : 0 < n) (nc : 2*C ≤ n)
    {S : Finset (Homot V)} (many : ∀ g ∈ S, Rich P Q n C g) :
    S.card ≤ (2*C^2*k)*n := by
  let r := fun (g : Homot V) (z : (V × V) × V) =>
    z.1.1 ≠ z.1.2 ∧ g.atPoint z.1.1 = z.2 ∧ g.atPoint z.1.2 ∈ Q
  let T := (P ×ˢ P) ×ˢ Q
  have many' (g : Homot V) (hg : g ∈ S) : n^2 ≤ 2*C^2*(T.filter (r g)).card := by
    let H := hits P Q g
    have h : n ≤ C*H.card := many g hg
    have hc : 0 < C := Nat.pos_of_mul_pos_right (hn.trans_le h)
    have two : 2 ≤ H.card := Nat.le_of_mul_le_mul_left (by rw [mul_comm]; exact nc.trans h) hc
    have le : H.card^2 ≤ 2*H.offDiag.card := by
      rw [offDiag_card]
      have hd : 2*H.card ≤ H.card*H.card := Nat.mul_le_mul_right _ two
      rw [sq]
      omega
    have sub : H.offDiag.card ≤ (T.filter (r g)).card := by
      refine card_le_card_of_injOn (fun x => (x,g.atPoint x.1)) ?_
        (fun _ _ _ _ e => congrArg Prod.fst e)
      intro x hx
      obtain ⟨a,b,c⟩ := mem_offDiag.mp hx
      obtain ⟨ax,ay⟩ := mem_filter.mp a
      obtain ⟨bx,by'⟩ := mem_filter.mp b
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ax,bx⟩,ay⟩,c,rfl,by'⟩
    calc
      _ ≤ (C*H.card)^2 := Nat.pow_le_pow_left h _
      _ = C^2*H.card^2 := mul_pow ..
      _ ≤ C^2*(2*(T.filter (r g)).card) := Nat.mul_le_mul_left _
        (le.trans (Nat.mul_le_mul_left _ sub))
      _ = _ := by ring
  have few (z : (V × V) × V) (_ : z ∈ T) :
      (S.filter fun g => r g z).card ≤ k := by
    refine cap_image cap _ (fun g => g.atPoint z.1.2) ?_
      (fun _ h => (mem_filter.mp h).2.2.2) z.2 (z.1.2-z.1.1) ?_
    · intro g hg h hh e
      obtain ⟨_,ne,a,_⟩ := mem_filter.mp hg
      exact eq_of_two ne (a.trans (mem_filter.mp hh).2.2.1.symm) e
    · intro g hg
      obtain ⟨_,_,a,_⟩ := mem_filter.mp hg
      refine ⟨g.scale,?_⟩
      rw [← a]
      simp [atPoint,smul_sub,add_assoc]
  have t : T.card ≤ (n*n)*n := by
    dsimp [T]
    rw [card_product,card_product]
    exact Nat.mul_le_mul (Nat.mul_le_mul pn pn) qn
  apply Nat.le_of_mul_le_mul_left (c := n^2) _ (by positivity)
  exact ((count_inc S T r (n:=n^2) (C:=2*C^2) (k:=k) many' few).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t))).trans_eq (by ring)

/-- For maps on a line in parameter space, at most one input can have
a constant image. Count all other matches using the target's cap. -/
theorem rich_thin {P Q : Finset V} {k n C : ℕ} (pn : P.card ≤ n)
    (cap : Capped Q k) (hn : 0 < n) (nc : 2*C ≤ n)
    {S : Finset (Homot V)} (many : ∀ g ∈ S, Rich P Q n C g) :
    Thin S (2*C*k+1) := by
  intro T ts col
  obtain ⟨a,b,p,v,l⟩ := col
  by_cases deg : b = 0 ∧ v = 0
  · obtain ⟨rfl,rfl⟩ := deg
    refine le_trans (b := 1) (card_le_one.mpr ?_) (by omega)
    intro g hg h hh
    obtain ⟨_,s,u⟩ := l g hg
    obtain ⟨_,t,w⟩ := l h hh
    simp only [mul_zero,smul_zero,add_zero] at s t u w
    exact Homot.ext (s.trans t.symm) (u.trans w.symm)
  let r := fun (g : Homot V) (x : V) => g.atPoint x ∈ Q ∧ v + b • x ≠ 0
  have distinct {x y : V} (ex : v+b • x = 0) (ey : v+b • y = 0) : x = y := by
    have nz : b ≠ 0 := by
      intro e
      exact deg ⟨e,by simpa [e] using ex⟩
    have s : b • (x-y) = 0 := by
      rw [smul_sub]
      exact sub_eq_zero.mpr (add_left_cancel (ex.trans ey.symm))
    exact sub_eq_zero.mp ((smul_eq_zero.mp s).resolve_left nz)
  have many' (g : Homot V) (hg : g ∈ T) : n ≤ 2*C*(P.filter (r g)).card := by
    let Z := P.filter fun x => v+b • x = 0
    have sz : Z.card ≤ 1 :=
      card_le_one.mpr fun _ hx _ hy => distinct (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have incl : hits P Q g ⊆ (P.filter (r g)) ∪ Z := by
      intro x hx
      obtain ⟨xm,xq⟩ := mem_filter.mp hx
      by_cases e : v+b • x = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨xm,e⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨xm,xq,e⟩)
    have h := (show n ≤ C*(hits P Q g).card from many g (ts hg)).trans
      (Nat.mul_le_mul_left _ ((card_le_card incl).trans
        ((card_union_le ..).trans (Nat.add_le_add_left sz _))))
    nlinarith only [nc,h]
  have few (x : V) (_ : x ∈ P) : (T.filter fun g => r g x).card ≤ k := by
    have val {g : Homot V} {t : ℝ} (s : g.scale = a+t*b) (o : g.offset = p+t • v) :
        g.atPoint x = (p + a • x) + t • (v+b • x) := by
      rw [atPoint,s,o,add_smul,mul_smul,smul_add]
      ac_rfl
    refine cap_image cap _ (fun g => g.atPoint x) ?_
      (fun _ h => (mem_filter.mp h).2.1) (p+a • x) (v+b • x) ?_
    · intro g hg h hh e
      obtain ⟨gm,_,nz⟩ := mem_filter.mp hg
      obtain ⟨u,s,o⟩ := l g gm
      obtain ⟨w,t,d⟩ := l h (mem_filter.mp hh).1
      have eq : (u-w) • (v+b • x) = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr (add_left_cancel ((val s o).symm.trans (e.trans (val t d))))
      obtain rfl := sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_right nz)
      exact Homot.ext (s.trans t.symm) (o.trans d.symm)
    · intro g hg
      obtain ⟨t,s,o⟩ := l g (mem_filter.mp hg).1
      exact ⟨t,val s o⟩
  refine le_trans ?_ (Nat.le_succ _)
  apply Nat.le_of_mul_le_mul_left _ hn
  exact ((count_inc T P r (n:=n) (C:=2*C) (k:=k) many' few).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pn))).trans_eq (by ring)


lemma rich_ratio {P Q : Finset V} {n C : ℕ} {a b : Homot V}
    (h : linked P (fun g x => g.atPoint x ∈ Q) C n a b) :
    Rich Q Q n C (a*b⁻¹) := by
  unfold Rich
  let r := fun g x => (g : Homot V).atPoint x ∈ Q
  have equate (p : V → Prop) (u v : DecidablePred p) : @filter _ p u P = @filter _ p v P :=
    congrArg (fun d => @filter _ p d P) (Subsingleton.elim _ _)
  have hh : n ≤ C * (P.filter fun x => r a x ∧ r b x).card := by
    exact le_trans h (Nat.mul_le_mul_left _ (congrArg card (equate (fun x =>
      r a x ∧ r b x) _ _)).le)
  refine hh.trans (Nat.mul_le_mul_left C (card_le_card_of_injOn b.atPoint ?_
    b.at_injective.injOn))
  intro x hx
  obtain ⟨_,am,bm⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨bm,by rw [mul_at,inv_at]; exact am⟩

theorem ratios {P Q : Finset V} {n C : ℕ} (S A : Finset (Homot V)) (sub : A ⊆ S)
    (paths : ∀ a ∈ A, ∀ b ∈ A, S.card ≤ 4*C*(S.filter fun i =>
      linked P (fun g x => g.atPoint x ∈ Q) (cutoff C) n a i ∧
      linked P (fun g x => g.atPoint x ∈ Q) (cutoff C) n b i).card) :
    S.card * (A*A⁻¹).card ≤ 4*C*((S*S⁻¹).filter (Rich Q Q n (cutoff C))).card^2 := by
  rw [sq]
  apply pairs_bound
  intro g hg
  obtain ⟨a,ha,u,hu,rfl⟩ := mem_mul.mp hg
  obtain ⟨b,hb,rfl⟩ := mem_inv.mp hu
  refine (paths a ha b hb).trans (Nat.mul_le_mul_left _ ?_)
  refine card_le_card_of_injOn (fun i => (a*i⁻¹,i*b⁻¹)) ?_
    (fun _ _ _ _ e => mul_right_cancel (congrArg Prod.snd e))
  intro i hi
  obtain ⟨im,ai,bi⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨?_,rich_ratio ai⟩,
    mem_filter.mpr ⟨?_,rich_ratio (linked_symm bi)⟩⟩,by dsimp; group⟩
  · exact mul_mem_mul (sub ha) (mem_inv.mpr ⟨i,im,rfl⟩)
  · exact mul_mem_mul im (mem_inv.mpr ⟨b,sub hb,rfl⟩)

def quotientBound (k C : ℕ) := (4*C^2*(2*(cutoff C)^2*k))^2+1

lemma quotient_size {n m a b t k C : ℕ} (hn : 0 < n)
    (ns : n ≤ C*m) (size : m ≤ 4*C*a) (step : m*b ≤ 4*C*t^2)
    (lin : t ≤ 2*(cutoff C)^2*k*n) : b ≤ quotientBound k C*a := by
  have u : n ≤ 4*C^2*a := (ns.trans (Nat.mul_le_mul_left _ size)).trans_eq (by ring)
  let c := 2*(cutoff C)^2*k
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ ≤ C*m*b := Nat.mul_le_mul_right _ ns
    _ = C*(m*b) := by ring
    _ ≤ C*(4*C*(c*n)^2) := Nat.mul_le_mul_left _
      (step.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lin _)))
    _ = (n*(4*C^2*c^2))*n := by dsimp [c]; ring
    _ ≤ (n*(4*C^2*c^2))*(4*C^2*a) := Nat.mul_le_mul_left _ u
    _ = n*((4*C^2*c)^2*a) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- An explicit size bound if at least n/C maps each match at least n/C inputs. -/
def threshold (k C : ℕ) :=
  2*cutoff C + 4*C^2*homotLimit (2*C*k+1) (quotientBound k C)

theorem finite_rich {P Q : Finset V} {k n C : ℕ} (pn : P.card ≤ n) (qn : Q.card ≤ n)
    (cp : Capped P k) (cq : Capped Q k) (hc : 0 < C)
    {S : Finset (Homot V)} (ns : n ≤ C*S.card)
    (many : ∀ g ∈ S, Rich P Q n C g) : n ≤ threshold k C := by
  by_cases small : n ≤ 2*cutoff C
  · exact small.trans (Nat.le_add_right ..)
  have hn : 0 < n := by omega
  have hs : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le ns))
  have hP : P.Nonempty := by
    obtain ⟨g,hg⟩ := hs
    have s : 0 < C*(hits P Q g).card := hn.trans_le (many g hg)
    exact card_pos.mp ((Nat.pos_of_mul_pos_left s).trans_le (card_filter_le ..))
  let r := fun (g : Homot V) x => g.atPoint x ∈ Q
  have d : ∀ i ∈ S, n ≤ C*(@filter _ (r i) (fun x => Classical.propDecidable _) P).card := by
    intro i hi
    have eq : @filter _ (r i) (fun x => Classical.propDecidable _) P = hits P Q i := by
      unfold hits
      exact congrArg (fun inst => @filter _ (r i) inst P) (Subsingleton.elim _ _)
    rw [eq]
    exact many i hi
  obtain ⟨A,sub,size,paths⟩ := select S P r hc hs hP pn d
  have step := ratios (P:=P) (Q:=Q) (n:=n) (C:=C) S A sub paths
  have lin := linear_bound qn qn cq hn (not_le.mp small).le
    (S := (S*S⁻¹).filter (Rich Q Q n (cutoff C))) (fun _ h => (mem_filter.mp h).2)
  have upper := quotient_size hn ns size step lin
  have le : 2*C ≤ n := by
    have h : C ≤ C^2 := by nlinarith
    unfold cutoff at small
    omega
  have thin : Thin A⁻¹ (2*C*k+1) := by
    apply rich_thin qn cp hn le
    intro g hg
    obtain ⟨a,ha,rfl⟩ := mem_inv.mp hg
    exact rich_inv (many a (sub ha))
  have bound := small_quotient (Nat.succ_pos _) thin upper
  unfold threshold
  calc
    _ ≤ C*(4*C*A.card) := ns.trans (Nat.mul_le_mul_left _ size)
    _ = 4*C^2*A.card := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ bound).trans (Nat.le_add_left ..)

/-- For any fixed C and k, the number of n/C-rich homotheties is o(n).
The inputs and outputs may differ, and the dimension is arbitrary. -/
theorem rich_sparse (k C R : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ P Q : Finset V, P.card ≤ n → Q.card ≤ n →
      Capped P k → Capped Q k → ∀ S : Finset (Homot V),
      (∀ g ∈ S, Rich P Q n C g) → R*S.card < n := by
  refine ⟨threshold k (max C R)+1,?_⟩
  intro n hn P Q pn qn cp cq S m
  by_contra! h
  have s : n ≤ max C R*S.card := h.trans (Nat.mul_le_mul_right _ (le_max_right ..))
  have t := finite_rich pn qn cp cq (lt_max_of_lt_left hc) s
    (fun g hg => (show n ≤ C*(hits P Q g).card from m g hg).trans
      (Nat.mul_le_mul_right _ (le_max_left ..)))
  omega

end
end OrchardRoots.Homot
