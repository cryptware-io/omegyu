import { Link } from 'react-router';
import { Listing, topic } from './topic';
import { Copy } from '../copy';
import { Council } from '../instruments';
import { OpeningPath } from '../opening';

const digest = '0x' + '00'.repeat(31) + '7b';

export const Recipes = [
  topic(
    'Require the lead and two reviewers',
    <>
      <p>
        A treasury requires its lead signer and at least two of three reviewers to approve a
        payment. A simple three-of-four vote would let the reviewers bypass the lead. Give the lead
        a weight of 2 and the committee a weight of 1. Set the threshold to 3. Clear the lead signer
        and select all three reviewers to test the rule.
      </p>
      <Council />
      <p>
        The contract implements the <a href="https://eips.ethereum.org/EIPS/eip-1271">ERC-1271</a>{' '}
        signature check with on-chain approvals. A council has a threshold and members. A member can
        be a signer or another council, with a weight in its parent.
      </p>
      <p>
        A Solidity <a href="https://docs.soliditylang.org/en/v0.8.33/types.html#enums">enum</a>{' '}
        gives you a tag. A signer still needs an account, while a committee needs another council.
        In Solidity, you can store the tag alongside both sets of fields and check which ones apply.
        In Lean, a sum type associates each choice with its own fields. For example, you can't
        construct a signer without an address.
      </p>
      <Listing name="Quorum" from="mutual" to="inductive Error" />
      <p>
        The vertical bars separate the alternatives. A member is either a signer or a committee.{' '}
        <code>mutual</code> lets the types refer to each other. If you add a third kind of member,
        Lean checks that you handle it in both validation and vote counting.
      </p>
    </>,
  ),
  topic(
    'Store the policy by node',
    <>
      <p>
        <code>deriving Storable</code> gives this mutually recursive family a node representation.
        An <a href="https://docs.soliditylang.org/en/v0.8.33/abi-spec.html">ABI</a> client supplies
        a finite array. Children come before their parent. The reviewers occupy indices 0 through 2
        and their council occupies index 3. The outer council comes last. The constructor checks the
        policy before storing it. Each signer can update one active digest without rewriting the
        policy or the votes of other signers.
      </p>
      <Listing name="Quorum" from="def validate" to="/-- Count a signer" />
      <p>
        A child contributes its assigned weight to its parent only if it passes its own threshold.
        If a signer has two seats, both count. Check the membership list before deployment.
      </p>
    </>,
  ),
  topic(
    'Fold the vote totals',
    <>
      <Listing name="Quorum" from="def tally" to="def setup" />
      <p>
        <code>Council.Fold U256 [Bytes32]</code> accepts the digest and returns a word at each node.
        The committee arm receives the result of its child. The quorum arm receives the results of
        its members. Adding those results tells Lean the type of the zero in{' '}
        <code>members.fold 0</code>.
      </p>
      <p>
        To count the caller's seats, write{' '}
        <code>let count &lt;- Ballot.store.policy.fold (seats caller)</code>. The same operation
        works on a policy supplied as an argument. In the constructor,{' '}
        <code>let _ &lt;- policy.fold validate</code> runs every check and discards the total.
      </p>
      <p>
        In the Lean editor, hover over a branch in <code>Council.Arms</code> and click{' '}
        <strong>Go to definition</strong>. The editor opens the original constructor, even when the
        types refer to each other.
      </p>
      <Listing name="Quorum" from="def validation" to="set_option maxHeartbeats" />
      <p>
        Set the stored digest for a signer to zero to revoke approval. The verifier accepts only a
        nonzero digest and an empty signature. The consuming application must bind the digest to its
        action, chain, validator, and nonce. Consume the nonce to prevent replay.
      </p>
    </>,
  ),
  topic(
    'Try a committee vote',
    <>
      <p>
        Open{' '}
        <Link to="/playground/?example=Quorum" target="_blank" rel="noopener">
          Quorum
        </Link>{' '}
        in a new tab and deploy the prefilled policy. Lean generated the constructor argument from
        the treasury definition below. Alice leads the council. Bob, Carol, and Dave review
        payments.
      </p>
      <ol>
        <li>
          Send <code>approveHash</code> as Alice and then Bob with the same digest. Copy the test
          value below for each call.
        </li>
        <li>
          Read <code>isValidSignature</code> with that digest and an empty signature (
          <code>0x</code>). Expect <code>0xffffffff</code>. One reviewer is missing.
        </li>
        <li>
          Send Carol's approval and read again. The result is now the ERC-1271 success value{' '}
          <code>0x1626ba7e</code>.
        </li>
      </ol>
      <p className="digest">
        <code>{digest}</code>
        <Copy value={digest} label="Copy digest" />
      </p>
    </>,
  ),
  topic(
    'Check every ballot in this policy',
    <>
      <Listing name="QuorumLaws" from="def treasury" to="private def ballot" />
      <Listing name="QuorumLaws" from="theorem treasury_quorum" to=" := by" />
      <p>
        This theorem covers all 16 ballots for four fixed test addresses and digest 123. The
        playground uses named accounts with the same weights. The proof's <code>ballot</code>{' '}
        function runs construction and the installed handlers. The voting controls above simulate
        the rule in JavaScript. To verify the proof in Lean, click <strong>Check</strong> below the
        listing. For another council, prove the rule for its own seats and weights. The cost of a
        traversal depends on the number of nodes.
      </p>
    </>,
  ),
];

export const Library = [
  topic(
    'Prove a single allocation',
    <>
      <p>
        An airdrop can store one immutable root and one claimed bit per index. Publish the
        allocations so every account can rebuild the tree and generate its own proof. The allocation
        binds the index, recipient, and amount. Pass those expressions to <code>ABI.encode</code>
        as an ordinary Lean tuple. Lean infers their wire types in that order.
      </p>
      <Listing name="Airdrop" from="def allocation" to="def impl" />
      <p>
        The builder rejects repeated indices. It uses the{' '}
        <a href="https://github.com/OpenZeppelin/merkle-tree">OpenZeppelin standard tree</a>{' '}
        encoding for <code>(uint256,address,uint256)</code>. Hash the ABI encoding twice with
        Keccak-256. Sort the hashes into a complete binary heap and sort each pair before hashing
        it.
      </p>
    </>,
  ),
  topic(
    'Build roots and generate proofs',
    <>
      <p>
        Choose a tree based on how you update the data. Build the tree and generate proofs in Lean.
        Use the matching verifier in your contract to check paths in the EVM.
      </p>
      <dl className="terms">
        <dt>Binary</dt>
        <dd>
          Use <code>Binary.ofArray?</code> and <code>binary keccak</code> for a fixed allocation
          set. Identical leaf hashes can share a path. Include the index in the leaf if identity
          matters.
        </dd>
        <dt>Perfect</dt>
        <dd>
          Use <code>Perfect.ofArray?</code> and <code>perfect height keccak</code> for exactly 2
          <sup>height</sup> leaves. Position determines the order of each pair. The verifier checks
          the index and the path length.
        </dd>
        <dt>Sparse</dt>
        <dd>
          Use <code>Sparse.member</code> and <code>Sparse.absent</code> to prove a key is occupied
          or vacant. The default height is 256. The mask marks the levels with a nondefault sibling.
          A deletion restores the zero leaf.
        </dd>
        <dt>Mountain range</dt>
        <dd>
          Use <code>append?</code> and <code>MountainRange.verify</code> for an append-only log. The
          proof supplies a path within a peak, the combined peaks to its right, and the peaks to its
          left in order from nearest to farthest. The root commits to the count.
        </dd>
      </dl>
      <p>
        The numbers in the last three examples stand for leaf hashes. Real applications need
        distinct encodings for leaves and internal nodes.
      </p>
      <Listing name="Openings" />
    </>,
  ),
  topic(
    'Rebuild a root from two siblings',
    <>
      <p>
        Select a leaf in the perfect tree. The verifier needs its neighbor and the hash of the
        opposite pair. The index tells the verifier which side each sibling belongs on. Change the
        leaf and keep the same proof to see which hashes change.
      </p>
      <OpeningPath />
      <p>
        Read siblings from leaf to root, starting with the low index bit. In the sparse format, a
        present leaf hashes the byte <code>0x01</code>, key, and value. In the mountain range,
        combine peaks from right to left and hash <code>0x02</code>, the count, and the result. Each
        word occupies 32 bytes in big-endian order. These two formats are specific to Omegyu.
      </p>
      <p>
        The tree laws cover reconstruction, updates, and proof generation. The execution laws
        specify how each verifier handles a well-formed path, assuming the node hash behaves as
        specified. A wrong root returns false. A malformed path can revert. Cryptographic binding
        remains an assumption.
      </p>
    </>,
  ),
  topic(
    'Settle a claim',
    <>
      <Listing name="Airdrop" from="def impl" to="def contract" />
      <p>
        Anyone can pay the gas. The handler checks the proof, sets the bit, and pays the account in
        the leaf. The transient lock blocks another claim during the transfer. A revert restores the
        previous bitmap. The{' '}
        <Link to="/docs/calls/#read-the-token-address-from-the-constructor">call restriction</Link>{' '}
        fixes the token, method, and ether value.
      </p>
      <Listing name="ClaimLaws" from="theorem claim_settles" to=" := by" />
      <p>
        The law assumes faithful token accounting and a successful call. It proves that the payment
        matches the verified allocation, the other claim flags stay unchanged, and the handler
        releases the lock. The distributor must fund the contract and publish the correct root.
      </p>
    </>,
  ),
];
