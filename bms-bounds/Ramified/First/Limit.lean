import Ramified.First.Near

/-! Every switch, bit and arithmetic sample survives the limit.
The samples preserve all tests, including negative test outcomes. -/

namespace BMSBounds.Ramified.First
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (Program)
variable {a : Program} {X Y s R : Bits M}

theorem agree_near {L : Neighborhood M} {f g : Bits M → Bits M}
    (u : ∀ k, Stable L R (fun w => f w k)) (v : ∀ k, Stable L R (fun w => g w k))
    (p : L.near (fun w => f w=g w)) : f R=g R := by
  funext k
  obtain ⟨w,e,b,c⟩ := L.hit (L.both p (L.both (u k) (v k)))
  dsimp only at b
  rw [e] at b
  exact propext (b.symm.trans c)

variable (hm : Theory.Models M (theory n)) (h : (agenda X Y a).Stream s) (r : Decode s R)
include hm h r

theorem samples (j k : Num M) :
    ∃ e t, Search.chosen s (dataTime j k) (pair e t) ∧ (e=zero M ↔ entry R j k) ∧
      (around hm h).near (fun w => sample X X (entry w j) a k t) := by
  obtain ⟨d,m⟩ := h.full (dataTime j k)
  have near := fit_near hm h m.1
  obtain ⟨w,p,b⟩ := (around hm h).hit ((around hm h).both near (bits_near hm h r j k))
  obtain ⟨e,t,rfl,u,_⟩ := p.2 j k rfl
  refine ⟨e,t,m,u.trans b,?_⟩
  apply (around hm h).mono near
  intro w' q
  obtain ⟨e',t',eq,_,g⟩ := q.2 j k rfl
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm eq
  exact g

theorem limit_entry (j : Num M) :
    (∀ b, Stable (around hm h) R (fun w => Search.valid a ⟨X,X,b⟩ (entry w j))) ∧
    ∀ k d, graph s (dataTime j k) d → Search.fits a ⟨X,X,zero M⟩ (entry R j) k d := by
  choose e t m bit data using samples hm h r j
  let L := image (around hm h) (fun w => entry w j)
  have input : ∀ k, Stable L (entry R j) (fun w => w k) := bits_near hm h r j
  obtain ⟨all,d⟩ := converge hm X X input a t data
  exact ⟨fun b => all b (zero M),fun k _ g => ⟨e k,t k,(m k).2 _ g,bit k,d k⟩⟩

theorem limit_valid : valid X Y a R := by
  let L := around hm h
  have ok : L.near (valid X Y a) := valid_near hm h
  have outBits (i k) : Stable L R (fun w => out w i k) := bits_near hm h r i _
  refine ⟨?_,?_,?_⟩
  · exact agree_near (f:=fun w => out w (zero M)) (g:=fun _ => X) (outBits _) (fun _ => Stable.const _)
      (L.mono ok fun _ v => v.1)
  · exact agree_near (f:=fun w => out w (succ (zero M))) (g:=fun _ => Y) (outBits _) (fun _ => Stable.const _)
      (L.mono ok fun _ v => v.2.1)
  intro i k b active
  let j := pos i k b
  have hit := L.both ok ((flags hm h r j).holds active)
  refine ⟨?_,?_,?_⟩
  · exact agree_near (f:=fun w => fst (snd (entry w j))) (fun _ => bits_near hm h r j _)
      (outBits i) (L.mono hit fun _ p => (p.1.2.2 _ _ _ p.2).1)
  · exact agree_near (f:=fun w => snd (snd (entry w j))) (fun _ => bits_near hm h r j _)
      (outBits k) (L.mono hit fun _ p => (p.1.2.2 _ _ _ p.2).2.1)
  · exact ((limit_entry hm h r j).1 b).actual (L.mono hit fun _ p => (p.1.2.2 _ _ _ p.2).2.2)

theorem limit_fit (i d : Num M) (m : graph s i d) : fit X a R i d := by
  constructor
  · rintro j rfl
    obtain ⟨w,f,u⟩ := (around hm h).hit
      ((around hm h).both (fit_near hm h m) (flags hm h r j))
    exact (f.1 j rfl).trans u
  · rintro j k rfl
    exact (limit_entry hm h r j).2 k d m

#print axioms limit_valid
#print axioms limit_fit

end BMSBounds.Ramified.First
