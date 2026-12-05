import GateSaturation
import QuotientGates
import NodeFamily
import SupportedGates

/-! Ground numerical inputs, selected set names and genuine binary gate
    templates shared by syntax matching and the quotient truth proof. -/
namespace BMSBounds.GateWireData

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S)
open LiteralGates (Atom)
open BM4GateProof.Arithmetic (Wire Gate)
open DeclarationSearch (Params)
open ProofSearch (NumericTerm Literal)

def ground : (k : Nat) → Params (NodeFamily.extras k F) → NumericTerm → Params (NodeFamily.source k F)
  | 0,p,t => .num t p
  | k+1,.set x p,t => .set x (ground k p t)

def symbol (p : Params F) (ns : Fin (k+1) → Nat) : Wire (Atom F) k → Nat
  | .reg i => ns i.succ
  | .input (.member _ s) => s.elim (ns 0) (ArithmeticSearch.setParam p)
  | .input _ => ns 0

def params (p : Params F) (ns : Fin (k+1) → Nat) (l r : Wire (Atom F) k) : Params (S::S::F) :=
  .set (symbol p ns l) (.set (symbol p ns r) p)

def data (p : Params F) (ns : Fin (k+1) → Nat) (pushed : Bool) (l r : Wire (Atom F) k) : GateSaturation.Spec :=
  ⟨S::S::F,params p ns l r,QuotientGates.atom .here (QuotientGates.inputAddress pushed) l,
    QuotientGates.atom (.there .here) (QuotientGates.inputAddress pushed) r⟩

def gateSpec (p : Params F) (ns : Fin (k+1) → Nat) : Gate (Atom F) k → GateSaturation.Spec
  | .nand l r => data p ns false l r
  | .allNeg w => data p ns true w w

def root (p : Params F) (ns : Fin (k+1) → Nat) (w : Wire (Atom F) k) : Literal :=
  (QuotientGates.atom .here (.literal 0) w).fact (params p ns w w) (.numeral 0) (.numeral 0)

end BMSBounds.GateWireData
