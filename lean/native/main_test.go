package main

import (
	bls "github.com/consensys/gnark-crypto/ecc/bls12-381"
	bn "github.com/consensys/gnark-crypto/ecc/bn254"
	"testing"
)

func TestCurveBoundary(t *testing.T) {
	_, _, g1, g2 := bn.Generators()
	x, y := g1.RawBytes(), g2.RawBytes()
	if !member(&bn.G1Affine{}, x[:]) || !member(&bn.G2Affine{}, y[:]) {
		t.Fatal("BN254 generators")
	}
	// A compressed infinity with trailing bytes is not a 64-byte point.
	bad := make([]byte, 64)
	bad[0] = 0x40
	if member(&bn.G1Affine{}, bad) {
		t.Fatal("trailing bytes")
	}
	_, _, p, q := bls.Generators()
	a, b := p.Bytes(), q.Bytes()
	if !member(&bls.G1Affine{}, a[:]) || !member(&bls.G2Affine{}, b[:]) {
		t.Fatal("BLS generators")
	}
	if member(&bls.G1Affine{}, a[:47]) {
		t.Fatal("truncated point")
	}
}
