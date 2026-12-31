import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformPayload
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformSecret
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.KeyProducts
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootHandoff

/-!
# Compiled generation of a public key and its trapdoor on a circuit tape

The eleven launches of trap_gen reuse the left row and the secret
written by the uniform sampler. The host reads the status only after generating
the caches. A failed rejection window still produces valid operands for
those launches. Its failure is never turned into a usable key.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Keygen
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Transform Gates SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile
open Maximum (touches)

noncomputable section

variable {w radix : ℕ} {key coins : Buffer} {R M : Mem} {heap : List Alloc}
  {pub : Public w} {t : Secret w} {out : Output w}

/-- The forward transforms read their tables from the first launch and
their input words from the second one. -/
structure Sources (key : Buffer) (R M : Mem) (s : Ntt.Pair (w*136)) (a : Ntt.Batch 136)
    (lo hi left : Buffer) : Prop where
  secret : s.Layout true
  publicRow : a.Layout true 2013265921
  main : (Roots.origin key false true).Feeds R lo (s.start true) 8 2050 0 0
  aux : (Roots.origin key true true).Feeds R hi (s.start true) 8 2050 0 0
  publicTable : (Roots.origin key false true).Feeds R left (a.start true) 8 2050 0 0
  lower : Roots.Views lo true s.lo
  upper : Roots.Views hi true s.hi
  single : Roots.Views left true a.ports
  mainWords : key.Feeds M s.lo.src (s.start true) 4 (w*136*1024) (KeyLayout.secretLo w) 0
  auxWords : key.Feeds M s.hi.src (s.start true) 4 (w*136*1024) (KeyLayout.secretHi w) 0
  leftWords : key.Feeds M a.ports.src (a.start true) 4 (136*1024) 16400 0

/-- Both views of the secret, the full public row and the Gram caches. -/
def Prepare (radix : ℕ) (key : Buffer) (R M : Mem) (pub : Public w) (t : Secret w) (out : Output w) :=
  ∀ (s : Ntt.Pair (w*136)) (a : Ntt.Batch 136) (lo hi left : Buffer),
    Sources key R M s a lo hi left →
    ∃ z, Result (Ntt.machine (w*136) 2 s.packed s.heap true) z ∧
      SecretWords s.lo.dst z.mem mainTable t ∧ SecretWords s.hi.dst z.mem auxTable t ∧
      ∃ y, Result (Ntt.machine 136 1 a.packed a.heap true) y ∧
        PublicProduct radix pub s.lo.dst z.mem a.ports.dst y.mem ∧
          GramProduct key R M pub t out s.lo.dst z.mem

theorem prepare (tables : Roots.Tables key R) (gen : Generated radix pub t)
    (data : Uniform.Payload key M pub t) (flag : Published key M pub t out) :
    Prepare radix key R M pub t out := by
  intro s a lo hi left src
  obtain ⟨z,secret,main,aux⟩ := Uniform.secretTransforms gen data s
    (src.secret.ready tables src.main src.aux src.lower src.upper) src.mainWords src.auxWords
  obtain ⟨y,leftRun,words⟩ := Uniform.leftTransforms data a
    (src.publicRow.ready (a := false) tables src.publicTable src.single) src.leftWords
  exact ⟨z,secret,main,aux,y,leftRun,publicProduct gen main words,gramProduct tables gen flag main⟩

/-- Each of the eleven launches uses one of these eight decoded entries.
The same forward transform and product run on several arrays. This is
also the target for certificates generated from a fresh CUDA build. -/
structure Decoded (radix w : ℕ)
    (roots uniform forward product subtract identity inverse norm : Artifact) : Prop where
  tables : decodeEntry roots = some roots_kernel
  draw : decodeEntry uniform = some (Uniform.kernel w)
  ntt : decodeEntry forward = some ntt_forward_kernel
  multiply : decodeEntry product = some raw_matrix_mul_kernel
  right : decodeEntry subtract = some (Subtract.kernel radix)
  diagonal : decodeEntry identity = some (Identity.kernel w)
  restore : decodeEntry inverse = some ntt_inverse_kernel
  measure : decodeEntry norm = some (Sum.Norm.kernel w)

theorem archived : Decoded 2 31 rootsArt uniformArt ntt_forwardArt raw_matrix_mulArt
    subtractArt identityArt ntt_inverseArt normArt := by
  refine ⟨roots_ptx_decoded,Uniform.decoded,ntt_forward_ptx_decoded,raw_matrix_mul_ptx_decoded,
    ?_,?_,ntt_inverse_ptx_decoded,?_⟩
  · rw [Subtract.binary, subtract_ptx_decoded]
  · rw [Identity.binary, identity_ptx_decoded]
  · rw [Sum.Norm.binary, norm_ptx_decoded]

def Executes (radix w : ℕ) (key coins : Buffer) (roots uniform : List Alloc) (out : Output w) :=
  Maximum.Executes (Roots.machine key.addr roots) (fun l => ∃ i, Roots.writes key i l)
    (fun z => Roots.Tables key z.mem ∧
      Maximum.Executes (Uniform.machine w key coins uniform)
        (touches (Uniform.writes (w := w) key) (Uniform.status w key)) (fun y =>
          ∃ (pub : Public w) (t : Secret w), Generated radix pub t ∧
            Prepare radix key z.mem y.mem pub t out))

/-- On every byte tape including those with an incomplete window. -/
theorem onBytes (hb : 2 ≤ radix) (hc : 2013265921 ≤ radix^w) (hw : w ≤ 60)
    {roots : List Alloc} (fit : key.Fits roots 65600)
    (admit : (Roots.launch key.addr roots).Admits roots_kernel)
    {v : ByteArray} (h : Uniform.Input w key coins heap (inputWords v)) :
    Executes radix w key coins roots heap (Layout.trapGen radix w v) := by
  obtain ⟨d,hd,generated⟩ := Roots.tables fit admit
  rw [roots_ptx_decoded, Option.some.injEq] at hd
  subst d
  apply generated.map
  intro z tables
  refine ⟨tables,(Uniform.execute h).map ?_⟩
  intro y words
  obtain ⟨pub,t,gen,data,result⟩ :=
    Uniform.generated hb hc hw (Uniform.filled words.1 words.2)
  refine ⟨pub,t,gen,prepare tables gen data ?_⟩
  intro dst N link
  rcases result with ⟨output,ok⟩ | ⟨output,bad⟩
  · exact .inl ⟨link.read (i := 0) (by decide) ok,output⟩
  · exact .inr ⟨link.read (i := 0) (by decide) bad,output⟩

/-- Every tape, including a failed window, gives the circuit's joint output
for every gadget radix and digit count covered by the launch. -/
theorem trapdoor (hb : 2 ≤ radix) (hc : 2013265921 ≤ radix^w) (hw : w ≤ 60)
    {roots : List Alloc} (fit : key.Fits roots 65600)
    (admit : (Roots.launch key.addr roots).Admits roots_kernel)
    (x : SigabaNeo.Fixed.Env []) (r : BitVec (trapdoorSample radix w).circuit.coins)
    (h : Uniform.Input w key coins heap (inputWords (tapeBytes
      (r.cast (trapdoorSample_correct radix hw).coins).toFin))) :
    Executes radix w key coins roots heap (readKeyOutput ((trapdoorSample radix w).circuit.run x r)) := by
  rw [trapdoorSample_read hb hc hw]
  exact onBytes hb hc hw fit admit h

/-- Equality of the output laws includes aborts and the correlation
between the public and secret parts of every successful draw. -/
theorem distribution (hb : 2 ≤ radix) (hc : 2013265921 ≤ radix^w) (hw : w ≤ 60)
    (x : SigabaNeo.Fixed.Env []) :
    (uniformCoinBytes (8*Layout.keyWords w)).map (Layout.trapGen radix w) =
      ((trapdoorSample radix w).circuit.law x).map (readKeyOutput (w := w)) :=
  (Layout.key_law radix hw).trans (trapdoorSample_law hb hc hw x).symm

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Keygen
