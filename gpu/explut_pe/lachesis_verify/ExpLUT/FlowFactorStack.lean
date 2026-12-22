import ExpLUT.FlowFactorFrequencies

/-! Progressive stack initialization. Each signed input populates exactly eighteen bytes. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

macro "fclocal " n:term:max : tactic => `(tactic|
  (fcstore $n
   · simp [Factor.port, Factor.write, value, ofInt, put, stack, populated, *] <;>
       (intros; omega)))

theorem factor_pack_0 {f : Factor} {x : File} {w a b fuel : Nat}
    (hb : 30+b ≤ fuel)
    (src : Span f a 128 false) (localBase : x 6 = stack)
    (ptr : x 19 + finput f.wide = a)
    (tail : f.cost 50 x 96 b) :
    f.cost 23 x w fuel := by
  unfold Factor.cost at *
  fclocal 16
  fclocal 24
  fcload
  · refine src.read 8 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 32
  fclocal 40
  fclocal 48
  fcload
  · refine src.read 16 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 64
  fclocal 72
  fcload
  · refine src.read 24 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 80
  fclocal 88
  fclocal 96
  exact tail.more (by fcbudget)

theorem factor_pack_1 {f : Factor} {x : File} {a b fuel : Nat}
    (hb : 30+b ≤ fuel)
    (src : Span f a 128 false) (localBase : x 6 = stack)
    (ptr : x 19 + finput f.wide = a)
    (tail : f.cost 80 x 192 b) :
    f.cost 50 x 96 fuel := by
  unfold Factor.cost at *
  fcload
  · refine src.read 32 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 112
  fclocal 120
  fcload
  · refine src.read 40 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 128
  fclocal 136
  fclocal 144
  fcload
  · refine src.read 48 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 160
  fclocal 168
  fcload
  · refine src.read 56 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 176
  fclocal 184
  fclocal 192
  exact tail.more (by fcbudget)

theorem factor_pack_2 {f : Factor} {x : File} {a b fuel : Nat}
    (hb : 30+b ≤ fuel)
    (src : Span f a 128 false) (localBase : x 6 = stack)
    (ptr : x 19 + finput f.wide = a)
    (tail : f.cost 110 x 288 b) :
    f.cost 80 x 192 fuel := by
  unfold Factor.cost at *
  fcload
  · refine src.read 64 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 208
  fclocal 216
  fcload
  · refine src.read 72 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 224
  fclocal 232
  fclocal 240
  fcload
  · refine src.read 80 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 256
  fclocal 264
  fcload
  · refine src.read 88 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 272
  fclocal 280
  fclocal 288
  exact tail.more (by fcbudget)

theorem factor_pack_3 {f : Factor} {x : File} {a b fuel : Nat}
    (hb : 40+b ≤ fuel)
    (src : Span f a 128 false) (localBase : x 6 = stack)
    (ptr : x 19 + finput f.wide = a)
    (tail : f.cost 147 x 384 b) :
    f.cost 110 x 288 fuel := by
  unfold Factor.cost at *
  fcload
  · refine src.read 96 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 304
  fclocal 312
  fcload
  · refine src.read 104 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 320
  fclocal 328
  fclocal 336
  fcload
  · refine src.read 112 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 352
  fclocal 360
  fcload
  · refine src.read 120 ?_ (by decide) (by decide) (by decide)
    have hm := src.bound
    simp [value,ofInt]
    omega
  fclocal 368
  fclocal 376
  fclocal 384
  exact tail.more (by fcbudget)

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_pack_0
#print axioms Flow.factor_pack_1
#print axioms Flow.factor_pack_2
#print axioms Flow.factor_pack_3
end ExpLUT
