import SignField
import PinMotions

/-!
# Retaining all label equalities and all collinearities in both directions
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

variable {A J I E L : Type} {u : Ultrafilter A} [Field E] [Field L]

abbrev Coord (I E : Type) := I → Fin 2 → E

def det (x : Coord I E) (i j k : I) :=
  Balance.triple (x i 0,x i 1) (x j 0,x j 1) (x k 0,x k 1)

structure Shape (x : Coord I E) (y : Coord I L) : Prop where
  same : ∀ i j b, x i b = x j b ↔ y i b = y j b
  col : ∀ i j k, det x i j k = 0 ↔ det y i j k = 0

lemma map_det (f : E →+* L) (x : Coord I E) (i j k : I) :
    f (det x i j k) = det (fun l c => f (x l c)) i j k := by
  simp only [det,Balance.triple,map_sub,map_mul]

lemma shape_map {H : Type} [Field H] (v : Coord I H) (f : H →+* E) (g : H →+* L)
    {x : Coord I E} (eq : ∀ i b, f (v i b) = x i b) :
    Shape x (fun l c => g (v l c)) := by
  have e : x = fun i b => f (v i b) := (funext fun i => funext (eq i)).symm
  subst x
  constructor
  · intro i j b
    rw [f.injective.eq_iff,g.injective.eq_iff]
  intro i j k
  rw [←map_det,←map_det,map_eq_zero_iff _ f.injective,map_eq_zero_iff _ g.injective]

def lift (u : Ultrafilter A) (x : A → Coord I E) : Coord I (Ultra u E) :=
  fun i b => Germ.ofFun fun a => x a i b

omit [Field E] in
lemma represent_coords (v : Coord I (Ultra u E)) :
    ∃ x : A → Coord I E, lift u x = v := by
  have rep (a : Ultra u E) : ∃ r : A → E, Germ.ofFun r = a :=
    Germ.inductionOn a fun r => ⟨r,rfl⟩
  choose r h using rep
  exact ⟨fun a i b => r (v i b) a,funext fun i => funext fun b => h _⟩

omit [Field E] in
lemma pass_iff {r s t v : A → E} (h :
    ((Germ.ofFun r : Ultra u E) = Germ.ofFun s ↔ (Germ.ofFun t : Ultra u E) = Germ.ofFun v)) :
    ∀ᶠ a in (u : Filter A), r a = s a ↔ t a = v a := by
  rw [Germ.coe_eq,Germ.coe_eq] at h
  by_cases e : r =ᶠ[(u : Filter A)] s
  · exact (e.and (h.mp e)).mono fun _ b => iff_of_true b.1 b.2
  exact ((Ultrafilter.eventually_not.mpr e).and
    (Ultrafilter.eventually_not.mpr (mt h.mpr e))).mono fun _ b => iff_of_false b.1 b.2

lemma pass_shape [Finite I] {x y : A → Coord I E} (h : Shape (lift u x) (lift u y)) :
    ∀ᶠ a in (u : Filter A), Shape (x a) (y a) := by
  have same : ∀ᶠ a in (u : Filter A), ∀ i j b, x a i b = x a j b ↔ y a i b = y a j b :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun b =>
      pass_iff (u := u) (h.same i j b)
  have col : ∀ᶠ a in (u : Filter A), ∀ i j k, det (x a) i j k = 0 ↔ det (y a) i j k = 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
      pass_iff (u := u) (h.col i j k)
  exact (same.and col).mono fun _ p => ⟨p.1,p.2⟩

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.shape_map
#print axioms OrchardRoots.Shift.pass_shape
