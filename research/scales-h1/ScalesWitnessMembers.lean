import ScalesWitness0_0
import ScalesWitness0_16
import ScalesWitness0_32
import ScalesWitness0_48
import ScalesWitness0_64
import ScalesWitness0_80
import ScalesWitness0_96
import ScalesWitness0_112
import ScalesWitness0_128
import ScalesWitness0_144
import ScalesWitness0_160
import ScalesWitness0_176
import ScalesWitness0_192
import ScalesWitness0_208
import ScalesWitness0_224
import ScalesWitness0_240
import ScalesWitness0_256
import ScalesWitness0_272
import ScalesWitness0_288
import ScalesWitness0_304
import ScalesWitness0_320
import ScalesWitness0_336
import ScalesWitness0_352
import ScalesWitness0_368
import ScalesWitness0_384
import ScalesWitness0_400
import ScalesWitness0_416
import ScalesWitness1_0
import ScalesWitness1_16
import ScalesWitness1_32
import ScalesWitness1_48
import ScalesWitness1_64
import ScalesWitness1_80
import ScalesWitness1_96
import ScalesWitness1_112
import ScalesWitness1_128
import ScalesWitness1_144
import ScalesWitness1_160
import ScalesWitness1_176
import ScalesWitness1_192
import ScalesWitness1_208
import ScalesWitness1_224
import ScalesWitness1_240
import ScalesWitness1_256
import ScalesWitness1_272
import ScalesWitness1_288
import ScalesWitness1_304
import ScalesWitness1_320
import ScalesWitness1_336
import ScalesWitness1_352
import ScalesWitness1_368
import ScalesWitness1_384
import ScalesWitness1_400
import ScalesWitness1_416
import ScalesVerticalChecks
namespace ScalesSearch.Orbit
open Move
theorem slots0_0_16 (j : Nat) (lo : 0 ≤ j) (hi : j < 16) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 0) (len := 16) witnesses0_0 lo hi
theorem slots0_16_32 (j : Nat) (lo : 16 ≤ j) (hi : j < 32) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 16) (len := 16) witnesses0_16 lo hi
theorem slots0_32_48 (j : Nat) (lo : 32 ≤ j) (hi : j < 48) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 32) (len := 16) witnesses0_32 lo hi
theorem slots0_16_48 (j : Nat) (lo : 16 ≤ j) (hi : j < 48) : slotAgreement 0 j = true := by
  by_cases h : j < 32
  · exact slots0_16_32 j lo h
  · exact slots0_32_48 j (by omega) hi
theorem slots0_0_48 (j : Nat) (lo : 0 ≤ j) (hi : j < 48) : slotAgreement 0 j = true := by
  by_cases h : j < 16
  · exact slots0_0_16 j lo h
  · exact slots0_16_48 j (by omega) hi
theorem slots0_48_64 (j : Nat) (lo : 48 ≤ j) (hi : j < 64) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 48) (len := 16) witnesses0_48 lo hi
theorem slots0_64_80 (j : Nat) (lo : 64 ≤ j) (hi : j < 80) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 64) (len := 16) witnesses0_64 lo hi
theorem slots0_80_96 (j : Nat) (lo : 80 ≤ j) (hi : j < 96) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 80) (len := 16) witnesses0_80 lo hi
theorem slots0_64_96 (j : Nat) (lo : 64 ≤ j) (hi : j < 96) : slotAgreement 0 j = true := by
  by_cases h : j < 80
  · exact slots0_64_80 j lo h
  · exact slots0_80_96 j (by omega) hi
theorem slots0_48_96 (j : Nat) (lo : 48 ≤ j) (hi : j < 96) : slotAgreement 0 j = true := by
  by_cases h : j < 64
  · exact slots0_48_64 j lo h
  · exact slots0_64_96 j (by omega) hi
theorem slots0_0_96 (j : Nat) (lo : 0 ≤ j) (hi : j < 96) : slotAgreement 0 j = true := by
  by_cases h : j < 48
  · exact slots0_0_48 j lo h
  · exact slots0_48_96 j (by omega) hi
theorem slots0_96_112 (j : Nat) (lo : 96 ≤ j) (hi : j < 112) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 96) (len := 16) witnesses0_96 lo hi
theorem slots0_112_128 (j : Nat) (lo : 112 ≤ j) (hi : j < 128) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 112) (len := 16) witnesses0_112 lo hi
theorem slots0_128_144 (j : Nat) (lo : 128 ≤ j) (hi : j < 144) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 128) (len := 16) witnesses0_128 lo hi
theorem slots0_112_144 (j : Nat) (lo : 112 ≤ j) (hi : j < 144) : slotAgreement 0 j = true := by
  by_cases h : j < 128
  · exact slots0_112_128 j lo h
  · exact slots0_128_144 j (by omega) hi
theorem slots0_96_144 (j : Nat) (lo : 96 ≤ j) (hi : j < 144) : slotAgreement 0 j = true := by
  by_cases h : j < 112
  · exact slots0_96_112 j lo h
  · exact slots0_112_144 j (by omega) hi
theorem slots0_144_160 (j : Nat) (lo : 144 ≤ j) (hi : j < 160) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 144) (len := 16) witnesses0_144 lo hi
theorem slots0_160_176 (j : Nat) (lo : 160 ≤ j) (hi : j < 176) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 160) (len := 16) witnesses0_160 lo hi
theorem slots0_144_176 (j : Nat) (lo : 144 ≤ j) (hi : j < 176) : slotAgreement 0 j = true := by
  by_cases h : j < 160
  · exact slots0_144_160 j lo h
  · exact slots0_160_176 j (by omega) hi
theorem slots0_176_192 (j : Nat) (lo : 176 ≤ j) (hi : j < 192) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 176) (len := 16) witnesses0_176 lo hi
theorem slots0_192_208 (j : Nat) (lo : 192 ≤ j) (hi : j < 208) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 192) (len := 16) witnesses0_192 lo hi
theorem slots0_176_208 (j : Nat) (lo : 176 ≤ j) (hi : j < 208) : slotAgreement 0 j = true := by
  by_cases h : j < 192
  · exact slots0_176_192 j lo h
  · exact slots0_192_208 j (by omega) hi
theorem slots0_144_208 (j : Nat) (lo : 144 ≤ j) (hi : j < 208) : slotAgreement 0 j = true := by
  by_cases h : j < 176
  · exact slots0_144_176 j lo h
  · exact slots0_176_208 j (by omega) hi
theorem slots0_96_208 (j : Nat) (lo : 96 ≤ j) (hi : j < 208) : slotAgreement 0 j = true := by
  by_cases h : j < 144
  · exact slots0_96_144 j lo h
  · exact slots0_144_208 j (by omega) hi
theorem slots0_0_208 (j : Nat) (lo : 0 ≤ j) (hi : j < 208) : slotAgreement 0 j = true := by
  by_cases h : j < 96
  · exact slots0_0_96 j lo h
  · exact slots0_96_208 j (by omega) hi
theorem slots0_208_224 (j : Nat) (lo : 208 ≤ j) (hi : j < 224) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 208) (len := 16) witnesses0_208 lo hi
theorem slots0_224_240 (j : Nat) (lo : 224 ≤ j) (hi : j < 240) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 224) (len := 16) witnesses0_224 lo hi
theorem slots0_240_256 (j : Nat) (lo : 240 ≤ j) (hi : j < 256) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 240) (len := 16) witnesses0_240 lo hi
theorem slots0_224_256 (j : Nat) (lo : 224 ≤ j) (hi : j < 256) : slotAgreement 0 j = true := by
  by_cases h : j < 240
  · exact slots0_224_240 j lo h
  · exact slots0_240_256 j (by omega) hi
theorem slots0_208_256 (j : Nat) (lo : 208 ≤ j) (hi : j < 256) : slotAgreement 0 j = true := by
  by_cases h : j < 224
  · exact slots0_208_224 j lo h
  · exact slots0_224_256 j (by omega) hi
theorem slots0_256_272 (j : Nat) (lo : 256 ≤ j) (hi : j < 272) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 256) (len := 16) witnesses0_256 lo hi
theorem slots0_272_288 (j : Nat) (lo : 272 ≤ j) (hi : j < 288) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 272) (len := 16) witnesses0_272 lo hi
theorem slots0_256_288 (j : Nat) (lo : 256 ≤ j) (hi : j < 288) : slotAgreement 0 j = true := by
  by_cases h : j < 272
  · exact slots0_256_272 j lo h
  · exact slots0_272_288 j (by omega) hi
theorem slots0_288_304 (j : Nat) (lo : 288 ≤ j) (hi : j < 304) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 288) (len := 16) witnesses0_288 lo hi
theorem slots0_304_320 (j : Nat) (lo : 304 ≤ j) (hi : j < 320) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 304) (len := 16) witnesses0_304 lo hi
theorem slots0_288_320 (j : Nat) (lo : 288 ≤ j) (hi : j < 320) : slotAgreement 0 j = true := by
  by_cases h : j < 304
  · exact slots0_288_304 j lo h
  · exact slots0_304_320 j (by omega) hi
theorem slots0_256_320 (j : Nat) (lo : 256 ≤ j) (hi : j < 320) : slotAgreement 0 j = true := by
  by_cases h : j < 288
  · exact slots0_256_288 j lo h
  · exact slots0_288_320 j (by omega) hi
theorem slots0_208_320 (j : Nat) (lo : 208 ≤ j) (hi : j < 320) : slotAgreement 0 j = true := by
  by_cases h : j < 256
  · exact slots0_208_256 j lo h
  · exact slots0_256_320 j (by omega) hi
theorem slots0_320_336 (j : Nat) (lo : 320 ≤ j) (hi : j < 336) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 320) (len := 16) witnesses0_320 lo hi
theorem slots0_336_352 (j : Nat) (lo : 336 ≤ j) (hi : j < 352) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 336) (len := 16) witnesses0_336 lo hi
theorem slots0_352_368 (j : Nat) (lo : 352 ≤ j) (hi : j < 368) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 352) (len := 16) witnesses0_352 lo hi
theorem slots0_336_368 (j : Nat) (lo : 336 ≤ j) (hi : j < 368) : slotAgreement 0 j = true := by
  by_cases h : j < 352
  · exact slots0_336_352 j lo h
  · exact slots0_352_368 j (by omega) hi
theorem slots0_320_368 (j : Nat) (lo : 320 ≤ j) (hi : j < 368) : slotAgreement 0 j = true := by
  by_cases h : j < 336
  · exact slots0_320_336 j lo h
  · exact slots0_336_368 j (by omega) hi
theorem slots0_368_384 (j : Nat) (lo : 368 ≤ j) (hi : j < 384) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 368) (len := 16) witnesses0_368 lo hi
theorem slots0_384_400 (j : Nat) (lo : 384 ≤ j) (hi : j < 400) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 384) (len := 16) witnesses0_384 lo hi
theorem slots0_368_400 (j : Nat) (lo : 368 ≤ j) (hi : j < 400) : slotAgreement 0 j = true := by
  by_cases h : j < 384
  · exact slots0_368_384 j lo h
  · exact slots0_384_400 j (by omega) hi
theorem slots0_400_416 (j : Nat) (lo : 400 ≤ j) (hi : j < 416) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 400) (len := 16) witnesses0_400 lo hi
theorem slots0_416_422 (j : Nat) (lo : 416 ≤ j) (hi : j < 422) : slotAgreement 0 j = true := of_span (p := slotAgreement 0) (start := 416) (len := 6) witnesses0_416 lo hi
theorem slots0_400_422 (j : Nat) (lo : 400 ≤ j) (hi : j < 422) : slotAgreement 0 j = true := by
  by_cases h : j < 416
  · exact slots0_400_416 j lo h
  · exact slots0_416_422 j (by omega) hi
theorem slots0_368_422 (j : Nat) (lo : 368 ≤ j) (hi : j < 422) : slotAgreement 0 j = true := by
  by_cases h : j < 400
  · exact slots0_368_400 j lo h
  · exact slots0_400_422 j (by omega) hi
theorem slots0_320_422 (j : Nat) (lo : 320 ≤ j) (hi : j < 422) : slotAgreement 0 j = true := by
  by_cases h : j < 368
  · exact slots0_320_368 j lo h
  · exact slots0_368_422 j (by omega) hi
theorem slots0_208_422 (j : Nat) (lo : 208 ≤ j) (hi : j < 422) : slotAgreement 0 j = true := by
  by_cases h : j < 320
  · exact slots0_208_320 j lo h
  · exact slots0_320_422 j (by omega) hi
theorem slots0_0_422 (j : Nat) (lo : 0 ≤ j) (hi : j < 422) : slotAgreement 0 j = true := by
  by_cases h : j < 208
  · exact slots0_0_208 j lo h
  · exact slots0_208_422 j (by omega) hi
theorem slots1_0_16 (j : Nat) (lo : 0 ≤ j) (hi : j < 16) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 0) (len := 16) witnesses1_0 lo hi
theorem slots1_16_32 (j : Nat) (lo : 16 ≤ j) (hi : j < 32) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 16) (len := 16) witnesses1_16 lo hi
theorem slots1_32_48 (j : Nat) (lo : 32 ≤ j) (hi : j < 48) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 32) (len := 16) witnesses1_32 lo hi
theorem slots1_16_48 (j : Nat) (lo : 16 ≤ j) (hi : j < 48) : slotAgreement 1 j = true := by
  by_cases h : j < 32
  · exact slots1_16_32 j lo h
  · exact slots1_32_48 j (by omega) hi
theorem slots1_0_48 (j : Nat) (lo : 0 ≤ j) (hi : j < 48) : slotAgreement 1 j = true := by
  by_cases h : j < 16
  · exact slots1_0_16 j lo h
  · exact slots1_16_48 j (by omega) hi
theorem slots1_48_64 (j : Nat) (lo : 48 ≤ j) (hi : j < 64) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 48) (len := 16) witnesses1_48 lo hi
theorem slots1_64_80 (j : Nat) (lo : 64 ≤ j) (hi : j < 80) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 64) (len := 16) witnesses1_64 lo hi
theorem slots1_80_96 (j : Nat) (lo : 80 ≤ j) (hi : j < 96) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 80) (len := 16) witnesses1_80 lo hi
theorem slots1_64_96 (j : Nat) (lo : 64 ≤ j) (hi : j < 96) : slotAgreement 1 j = true := by
  by_cases h : j < 80
  · exact slots1_64_80 j lo h
  · exact slots1_80_96 j (by omega) hi
theorem slots1_48_96 (j : Nat) (lo : 48 ≤ j) (hi : j < 96) : slotAgreement 1 j = true := by
  by_cases h : j < 64
  · exact slots1_48_64 j lo h
  · exact slots1_64_96 j (by omega) hi
theorem slots1_0_96 (j : Nat) (lo : 0 ≤ j) (hi : j < 96) : slotAgreement 1 j = true := by
  by_cases h : j < 48
  · exact slots1_0_48 j lo h
  · exact slots1_48_96 j (by omega) hi
theorem slots1_96_112 (j : Nat) (lo : 96 ≤ j) (hi : j < 112) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 96) (len := 16) witnesses1_96 lo hi
theorem slots1_112_128 (j : Nat) (lo : 112 ≤ j) (hi : j < 128) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 112) (len := 16) witnesses1_112 lo hi
theorem slots1_128_144 (j : Nat) (lo : 128 ≤ j) (hi : j < 144) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 128) (len := 16) witnesses1_128 lo hi
theorem slots1_112_144 (j : Nat) (lo : 112 ≤ j) (hi : j < 144) : slotAgreement 1 j = true := by
  by_cases h : j < 128
  · exact slots1_112_128 j lo h
  · exact slots1_128_144 j (by omega) hi
theorem slots1_96_144 (j : Nat) (lo : 96 ≤ j) (hi : j < 144) : slotAgreement 1 j = true := by
  by_cases h : j < 112
  · exact slots1_96_112 j lo h
  · exact slots1_112_144 j (by omega) hi
theorem slots1_144_160 (j : Nat) (lo : 144 ≤ j) (hi : j < 160) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 144) (len := 16) witnesses1_144 lo hi
theorem slots1_160_176 (j : Nat) (lo : 160 ≤ j) (hi : j < 176) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 160) (len := 16) witnesses1_160 lo hi
theorem slots1_144_176 (j : Nat) (lo : 144 ≤ j) (hi : j < 176) : slotAgreement 1 j = true := by
  by_cases h : j < 160
  · exact slots1_144_160 j lo h
  · exact slots1_160_176 j (by omega) hi
theorem slots1_176_192 (j : Nat) (lo : 176 ≤ j) (hi : j < 192) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 176) (len := 16) witnesses1_176 lo hi
theorem slots1_192_208 (j : Nat) (lo : 192 ≤ j) (hi : j < 208) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 192) (len := 16) witnesses1_192 lo hi
theorem slots1_176_208 (j : Nat) (lo : 176 ≤ j) (hi : j < 208) : slotAgreement 1 j = true := by
  by_cases h : j < 192
  · exact slots1_176_192 j lo h
  · exact slots1_192_208 j (by omega) hi
theorem slots1_144_208 (j : Nat) (lo : 144 ≤ j) (hi : j < 208) : slotAgreement 1 j = true := by
  by_cases h : j < 176
  · exact slots1_144_176 j lo h
  · exact slots1_176_208 j (by omega) hi
theorem slots1_96_208 (j : Nat) (lo : 96 ≤ j) (hi : j < 208) : slotAgreement 1 j = true := by
  by_cases h : j < 144
  · exact slots1_96_144 j lo h
  · exact slots1_144_208 j (by omega) hi
theorem slots1_0_208 (j : Nat) (lo : 0 ≤ j) (hi : j < 208) : slotAgreement 1 j = true := by
  by_cases h : j < 96
  · exact slots1_0_96 j lo h
  · exact slots1_96_208 j (by omega) hi
theorem slots1_208_224 (j : Nat) (lo : 208 ≤ j) (hi : j < 224) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 208) (len := 16) witnesses1_208 lo hi
theorem slots1_224_240 (j : Nat) (lo : 224 ≤ j) (hi : j < 240) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 224) (len := 16) witnesses1_224 lo hi
theorem slots1_240_256 (j : Nat) (lo : 240 ≤ j) (hi : j < 256) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 240) (len := 16) witnesses1_240 lo hi
theorem slots1_224_256 (j : Nat) (lo : 224 ≤ j) (hi : j < 256) : slotAgreement 1 j = true := by
  by_cases h : j < 240
  · exact slots1_224_240 j lo h
  · exact slots1_240_256 j (by omega) hi
theorem slots1_208_256 (j : Nat) (lo : 208 ≤ j) (hi : j < 256) : slotAgreement 1 j = true := by
  by_cases h : j < 224
  · exact slots1_208_224 j lo h
  · exact slots1_224_256 j (by omega) hi
theorem slots1_256_272 (j : Nat) (lo : 256 ≤ j) (hi : j < 272) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 256) (len := 16) witnesses1_256 lo hi
theorem slots1_272_288 (j : Nat) (lo : 272 ≤ j) (hi : j < 288) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 272) (len := 16) witnesses1_272 lo hi
theorem slots1_256_288 (j : Nat) (lo : 256 ≤ j) (hi : j < 288) : slotAgreement 1 j = true := by
  by_cases h : j < 272
  · exact slots1_256_272 j lo h
  · exact slots1_272_288 j (by omega) hi
theorem slots1_288_304 (j : Nat) (lo : 288 ≤ j) (hi : j < 304) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 288) (len := 16) witnesses1_288 lo hi
theorem slots1_304_320 (j : Nat) (lo : 304 ≤ j) (hi : j < 320) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 304) (len := 16) witnesses1_304 lo hi
theorem slots1_288_320 (j : Nat) (lo : 288 ≤ j) (hi : j < 320) : slotAgreement 1 j = true := by
  by_cases h : j < 304
  · exact slots1_288_304 j lo h
  · exact slots1_304_320 j (by omega) hi
theorem slots1_256_320 (j : Nat) (lo : 256 ≤ j) (hi : j < 320) : slotAgreement 1 j = true := by
  by_cases h : j < 288
  · exact slots1_256_288 j lo h
  · exact slots1_288_320 j (by omega) hi
theorem slots1_208_320 (j : Nat) (lo : 208 ≤ j) (hi : j < 320) : slotAgreement 1 j = true := by
  by_cases h : j < 256
  · exact slots1_208_256 j lo h
  · exact slots1_256_320 j (by omega) hi
theorem slots1_320_336 (j : Nat) (lo : 320 ≤ j) (hi : j < 336) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 320) (len := 16) witnesses1_320 lo hi
theorem slots1_336_352 (j : Nat) (lo : 336 ≤ j) (hi : j < 352) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 336) (len := 16) witnesses1_336 lo hi
theorem slots1_352_368 (j : Nat) (lo : 352 ≤ j) (hi : j < 368) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 352) (len := 16) witnesses1_352 lo hi
theorem slots1_336_368 (j : Nat) (lo : 336 ≤ j) (hi : j < 368) : slotAgreement 1 j = true := by
  by_cases h : j < 352
  · exact slots1_336_352 j lo h
  · exact slots1_352_368 j (by omega) hi
theorem slots1_320_368 (j : Nat) (lo : 320 ≤ j) (hi : j < 368) : slotAgreement 1 j = true := by
  by_cases h : j < 336
  · exact slots1_320_336 j lo h
  · exact slots1_336_368 j (by omega) hi
theorem slots1_368_384 (j : Nat) (lo : 368 ≤ j) (hi : j < 384) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 368) (len := 16) witnesses1_368 lo hi
theorem slots1_384_400 (j : Nat) (lo : 384 ≤ j) (hi : j < 400) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 384) (len := 16) witnesses1_384 lo hi
theorem slots1_368_400 (j : Nat) (lo : 368 ≤ j) (hi : j < 400) : slotAgreement 1 j = true := by
  by_cases h : j < 384
  · exact slots1_368_384 j lo h
  · exact slots1_384_400 j (by omega) hi
theorem slots1_400_416 (j : Nat) (lo : 400 ≤ j) (hi : j < 416) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 400) (len := 16) witnesses1_400 lo hi
theorem slots1_416_422 (j : Nat) (lo : 416 ≤ j) (hi : j < 422) : slotAgreement 1 j = true := of_span (p := slotAgreement 1) (start := 416) (len := 6) witnesses1_416 lo hi
theorem slots1_400_422 (j : Nat) (lo : 400 ≤ j) (hi : j < 422) : slotAgreement 1 j = true := by
  by_cases h : j < 416
  · exact slots1_400_416 j lo h
  · exact slots1_416_422 j (by omega) hi
theorem slots1_368_422 (j : Nat) (lo : 368 ≤ j) (hi : j < 422) : slotAgreement 1 j = true := by
  by_cases h : j < 400
  · exact slots1_368_400 j lo h
  · exact slots1_400_422 j (by omega) hi
theorem slots1_320_422 (j : Nat) (lo : 320 ≤ j) (hi : j < 422) : slotAgreement 1 j = true := by
  by_cases h : j < 368
  · exact slots1_320_368 j lo h
  · exact slots1_368_422 j (by omega) hi
theorem slots1_208_422 (j : Nat) (lo : 208 ≤ j) (hi : j < 422) : slotAgreement 1 j = true := by
  by_cases h : j < 320
  · exact slots1_208_320 j lo h
  · exact slots1_320_422 j (by omega) hi
theorem slots1_0_422 (j : Nat) (lo : 0 ≤ j) (hi : j < 422) : slotAgreement 1 j = true := by
  by_cases h : j < 208
  · exact slots1_0_208 j lo h
  · exact slots1_208_422 j (by omega) hi
theorem member_correct (r : Fin 2) : ValidMembers r.val := by
  intro j i hit
  have small : j<422 := by
    by_contra bad
    have cmp := Bool.eq_false_iff.mpr (fun h => bad (Nat.blt_eq.mp h))
    simp [members,cmp] at hit
  have check : slotAgreement r.val j = true := by
    fin_cases r
    · exact slots0_0_422 j (Nat.zero_le _) small
    · exact slots1_0_422 j (Nat.zero_le _) small
  have good : members r.val j = acceptedMembers r.val j := Nat.eq_of_beq_eq_true check
  rw [good] at hit
  exact witnessed_mem hit
#print axioms member_correct
end ScalesSearch.Orbit
