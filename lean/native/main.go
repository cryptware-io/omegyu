// Package main exports gnark-crypto primitives. Protocol validation,
// key material, equations and encoding decisions all belong to Lean.
package main

/*
#include <stdint.h>
#include <stddef.h>
enum { FAULT = -1, BN254 = 0, BLS381 = 1 };
*/
import "C"

import (
	"math/big"
	"unsafe"

	bls "github.com/consensys/gnark-crypto/ecc/bls12-381"
	bn "github.com/consensys/gnark-crypto/ecc/bn254"
	"github.com/consensys/gnark-crypto/ecc/secp256k1/ecdsa"
)

// Each slice is borrowed for the duration of this call. The C side checks
// lengths before exposing a pointer. Gnark's decoders do not retain it.
func borrow(p *C.uint8_t, n int) []byte { return unsafe.Slice((*byte)(unsafe.Pointer(p)), n) }

func checked(status *C.int) {
	if recover() != nil {
		*status = C.FAULT
	}
}

func bit(ok bool) C.int {
	if ok {
		return 1
	}
	return 0
}

type point interface{ SetBytes([]byte) (int, error) }

// SetBytes checks canonical coordinates, curve and subgroup membership.
// Require exact consumption since gnark also accepts alternate point widths.
func member(p point, data []byte) bool {
	n, err := p.SetBytes(data)
	return err == nil && n == len(data)
}

//export gnark_member
func gnark_member(curve, group C.uint8_t, p *C.uint8_t) (result C.int) {
	defer checked(&result)
	switch {
	case curve == C.BN254 && group == 1:
		return bit(member(&bn.G1Affine{}, borrow(p, 64)))
	case curve == C.BN254 && group == 2:
		return bit(member(&bn.G2Affine{}, borrow(p, 128)))
	case curve == C.BLS381 && group == 1:
		return bit(member(&bls.G1Affine{}, borrow(p, 48)))
	case curve == C.BLS381 && group == 2:
		return bit(member(&bls.G2Affine{}, borrow(p, 96)))
	}
	return C.FAULT
}

// Arithmetic operates on already checked points. Failure to decode here
// means an inconsistent host, not a negative answer to a membership test.

//export gnark_add
func gnark_add(curve C.uint8_t, a, b, out *C.uint8_t) (result C.int) {
	defer checked(&result)
	switch curve {
	case C.BN254:
		var p, q bn.G1Affine
		if !member(&p, borrow(a, 64)) || !member(&q, borrow(b, 64)) {
			return C.FAULT
		}
		data := p.Add(&p, &q).RawBytes()
		copy(borrow(out, 64), data[:])
	case C.BLS381:
		var p, q bls.G1Affine
		if !member(&p, borrow(a, 48)) || !member(&q, borrow(b, 48)) {
			return C.FAULT
		}
		data := p.Add(&p, &q).Bytes()
		copy(borrow(out, 48), data[:])
	default:
		return C.FAULT
	}
	return 1
}

//export gnark_mul
func gnark_mul(curve C.uint8_t, a, scalar, out *C.uint8_t) (result C.int) {
	defer checked(&result)
	k := new(big.Int).SetBytes(borrow(scalar, 32))
	switch curve {
	case C.BN254:
		var p bn.G1Affine
		if !member(&p, borrow(a, 64)) {
			return C.FAULT
		}
		data := p.ScalarMultiplication(&p, k).RawBytes()
		copy(borrow(out, 64), data[:])
	case C.BLS381:
		var p bls.G1Affine
		if !member(&p, borrow(a, 48)) {
			return C.FAULT
		}
		data := p.ScalarMultiplication(&p, k).Bytes()
		copy(borrow(out, 48), data[:])
	default:
		return C.FAULT
	}
	return 1
}

func points[T any](data []byte, n int) ([]T, bool) {
	ps := make([]T, n)
	size := len(data) / n
	for i := range ps {
		if !member(any(&ps[i]).(point), data[i*size:(i+1)*size]) {
			return nil, false
		}
	}
	return ps, true
}

//export gnark_pair
func gnark_pair(curve C.uint8_t, a, b *C.uint8_t, count C.size_t) (result C.int) {
	defer checked(&result)
	n := int(count)
	if n <= 0 {
		return C.FAULT
	}
	var ok bool
	var err error
	switch curve {
	case C.BN254:
		ps, p := points[bn.G1Affine](borrow(a, n*64), n)
		qs, q := points[bn.G2Affine](borrow(b, n*128), n)
		if !p || !q {
			return C.FAULT
		}
		ok, err = bn.PairingCheck(ps, qs)
	case C.BLS381:
		ps, p := points[bls.G1Affine](borrow(a, n*48), n)
		qs, q := points[bls.G2Affine](borrow(b, n*96), n)
		if !p || !q {
			return C.FAULT
		}
		ok, err = bls.PairingCheck(ps, qs)
	default:
		return C.FAULT
	}
	if err != nil {
		return C.FAULT
	}
	return bit(ok)
}

//export gnark_recover
func gnark_recover(hash *C.uint8_t, parity C.uint8_t, r, s, out *C.uint8_t) (result C.int) {
	defer checked(&result)
	var pub ecdsa.PublicKey
	x := new(big.Int).SetBytes(borrow(r, 32))
	y := new(big.Int).SetBytes(borrow(s, 32))
	if pub.RecoverFrom(borrow(hash, 32), uint(parity), x, y) != nil || pub.A.IsInfinity() {
		return 0
	}
	data := pub.A.RawBytes()
	copy(borrow(out, 64), data[:])
	return 1
}

func main() {}
