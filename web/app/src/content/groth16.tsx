import { Link } from 'react-router';
import { sourcePath } from '../catalog';
import { Listing, topic } from './topic';
import { playgroundPath } from './routes';

const source =
  'https://github.com/cardano-scaling/snarkjs-circom-aiken/blob/a1f9a315563d926e6215934909c3758b62c366a2/lib/groth16/verifier.test.ak';

export const Groth16 = [
  topic(
    'Try the published proof',
    <>
      <p>
        A prover knows a private factor <var>a</var> such that <code>c = a * b</code>. The verifier
        sees the proof and the public values <code>[c, b]</code>. This{' '}
        <a href={source}>snarkjs example</a> uses <code>15 = 3 * 5</code>. You can check the proof
        without sending <var>a</var> to the contract. In this simple circuit, anyone can still
        recover <var>a</var> by dividing the public values.
      </p>
      <ol>
        <li>
          Open the <Link to={playgroundPath('Verifier')}>verifier in the playground</Link>. Under{' '}
          <strong>Local EVM</strong>, select <strong>Deploy Verifier</strong>. The constructor form
          contains the example key.
        </li>
        <li>
          Keep the sample proof and the two signals. Select <strong>Read</strong>. The method
          returns <code>true</code>.
        </li>
        <li>
          Change the first signal from <code>15</code> to <code>999</code>. Select{' '}
          <strong>Read</strong> again. The same proof returns <code>false</code> for these inputs.
        </li>
      </ol>
      <p>
        A proof can fail even when every point is valid. For example, replacing the proof's first
        point with the key's <code>alpha</code> also returns <code>false</code>. A malformed point
        or a scalar outside the field causes a revert.
      </p>
    </>,
  ),
  topic(
    'Set the key at deployment',
    <>
      <p>
        Use the example key only for testing. Choose a key for the circuit you trust. The
        constructor stores the key in the runtime bytecode. Callers can supply a proof and public
        inputs, but they can't substitute a key. Deploy another instance to use a different key.
      </p>
      <Listing name="Verifier" from="structure IVerifier" to="end Examples.Verifier" />
      <p>
        The <code>2</code> in <code>Key .bls12381 2</code> fixes the number of coefficients after
        the constant term. The public signals must have the same length. Each coordinate uses a
        128-bit high limb and a 256-bit low limb. For extension field elements, pass the real
        component first.
      </p>
      <Listing name="Groth16" from="structure KeyData" to="variable {V" />
      <p>
        For either curve, use <code>verifier</code> with a constructor key or <code>fixed</code> to
        embed a key at compile time. For example, <code>fixed .bn254 key</code> selects BN254 and
        derives the number of public inputs from the key.
      </p>
    </>,
  ),
  topic(
    'Check the pairing equation',
    <>
      <p>
        The <Link to={sourcePath('Omegyu.Std.Crypto.Groth16.Basic')}>standard library</Link> checks
        each public input against the scalar field order. Otherwise two integers that differ by that
        order could represent the same signal.
      </p>
      <p>
        The first multi-scalar multiplication computes <code>IC[0] + c * IC[1] + b * IC[2]</code>.
        The second negates the proof's point A. The pairing precompile checks all four pairs
        together. All three calls use the BLS12-381 precompiles from{' '}
        <a href="https://eips.ethereum.org/EIPS/eip-2537">EIP-2537</a>, available from Pectra.
      </p>
      <Listing name="Groth16" from="def pairs" to="def signals" />
      <p>
        The certificate limits <code>verifyProof</code> to 229,710 execution gas. The two G1
        operations cost 30,528 and 12,000 gas. The pairing check costs 168,100 gas. Each call
        requests the{' '}
        <Link to={sourcePath('Omegyu.Evm.Prague.Precompile.Prices')}>Prague price</Link> for its
        input count. An invalid point can consume the full grant.
      </p>
      <p>
        In the <Link to={sourcePath('Tests.Verifier')}>execution test</Link>, deployment cost
        656,217 gas for 2,752 bytes of runtime code. The first and second calls with the published
        proof each used 214,348 execution gas. Adding 28,000 intrinsic gas brings each receipt to
        242,348 gas. Changing a signal can change the cost of calldata.
      </p>
      <p>
        The ceiling covers more cases than this transaction. The checker allows cold account access
        and a delegation lookup for each call. Prague starts the precompiles warm, and neither
        address has a delegation in this test. That accounts for 15,300 gas of the difference. The
        remaining 62 gas covers other instructions and memory expansion.
      </p>
    </>,
  ),
  topic(
    'Read the handler proof',
    <>
      <p>
        Assume that the deployment contains the chosen key and the precompiles implement the
        specified arithmetic. Whenever the pairing equation gives a Boolean result, the installed
        method returns that result and leaves state unchanged. The{' '}
        <Link to={sourcePath('Omegyu.Std.Crypto.Groth16.Correct')}>general proof</Link> covers any
        positive number of public signals that fits the verifier's index range. The{' '}
        <Link to={sourcePath('Omegyu.Std.Crypto.Groth16.BN254.Law')}>BN254 proof</Link> and the{' '}
        <Link to={sourcePath('Omegyu.Std.Crypto.Groth16.BLS12381.Law')}>BLS12-381 proof</Link>{' '}
        connect the curve operations to that equation.
      </p>
      <Listing name="VerifierLaws" from="theorem verifies" to=" := by" />
      <p>
        For the published points, the{' '}
        <Link to={sourcePath('Examples.Crypto.Verifier.Vectors')}>vector proofs</Link> assume
        independently computed curve sums and pairing products. Lean compares the two sides. The
        execution test runs the compiled bytecode with gnark-crypto and uses no precomputed
        products.
      </p>
      <Listing name="VerifierVectors" from="structure Assumptions" to="/-- The public method" />
      <Listing name="VerifierVectors" from="theorem valid" to=" := by" />
      <Listing name="VerifierVectors" from="theorem wrong_signal" to=" := by" />
      <Listing name="VerifierVectors" from="theorem wrong_proof" to=" := by" />
      <p>
        You still need to check the circuit, its trusted setup, and the key you deploy. The theorem
        assumes the cryptographic operations are correct.
      </p>
    </>,
  ),
];
