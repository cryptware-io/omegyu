import { Link } from 'react-router';
import { Code, Terminal } from '../code';
import { filePath, sourcePath } from '../catalog';
import steps from '../generated/deployment.json';
import { solidity } from './parallel';
import { topic } from './topic';

export const Deployment = [
  topic(
    'Start with the Foundry project',
    <>
      <p>
        Lake builds the contract and writes its ABI and bytecode. Forge compiles the deployment
        scripts. The starter includes a counter, an upgradeable version, a proxy, and tests for all
        three. From a checkout, build the starter and run its tests.
      </p>
      <Terminal
        text={
          'git submodule update --init lean/native/gnark-crypto\nnix develop\njust foundry\ncd foundry'
        }
      />
      <p>
        For the shortest path, skip to <a href="#start-a-local-chain">Start a local chain</a>. To
        work outside the repository, install <a href="https://lean-lang.org/install/">Elan</a>,{' '}
        <a href="https://getfoundry.sh/introduction/installation/">Foundry</a>, <code>jq</code>, and
        the GitHub CLI. Choose a published tag from{' '}
        <a href="https://github.com/cryptware-io/omegyu/releases">Releases</a>. The archive includes
        the matching library sources. The example uses the planned first release.
      </p>
      <Terminal text={steps.install} />
    </>,
  ),
  topic(
    'Add Omegyu to a Lake package',
    <>
      <p>
        Skip this section if you use the starter. To create your own project, start in an empty
        directory. For an existing project, use the matching Lean version and add only the
        dependency.
      </p>
      <Terminal text={steps.project} />
      <p>
        Append the following entry to <code>lakefile.toml</code>. To use a local checkout, replace
        the <code>git</code> and <code>rev</code> lines with <code>path = "../omegyu"</code>. Run{' '}
        <code>lake update omegyu</code> and commit the generated manifest.
      </p>
      <Code readOnly language="toml" name="lakefile.toml" text={steps.dependency} />
      <p>
        Replace <code>Counter.lean</code> with this contract. Unlike the playground counter, it
        takes a starting value. The type of <code>setup</code> adds one <code>uint256</code> to the
        constructor ABI.
      </p>
      <Code readOnly language="lean" name="Counter.lean" text={steps.counter} />
      <p>
        Save the exporter as <code>Main.lean</code>. Build the imported modules, run the exporter,
        and inspect the ABI and storage layout.
      </p>
      <Code readOnly language="lean" name="Main.lean" text={steps.exporter} />
      <Terminal text={steps.build} />
      <p>
        For Forge, copy <code>foundry.toml</code> and the <code>script</code> directory from the
        starter. The direct deployment needs only <code>Counter.json</code>. The{' '}
        <a href="https://github.com/cryptware-io/omegyu/blob/master/docs/getting-started.md#add-forge-scripts">
          package guide
        </a>{' '}
        explains how to add the proxy and both implementation artifacts.
      </p>
    </>,
  ),
  topic(
    'Start a local chain',
    <>
      <p>Run Anvil in a separate terminal. Keep it running through the upgrade.</p>
      <Terminal text={steps.chain} />
      <p>
        In the project terminal, select the first account. Use <code>--unlocked</code> only with
        your private local Anvil instance.
      </p>
      <Terminal text={steps.signer} />
    </>,
  ),
  topic(
    'Deploy directly with Cast',
    <>
      <p>
        Read the constructor types from the ABI. Pass the creation bytecode and the starting value
        to Cast. The command reads the address from the receipt, then calls the getter.
      </p>
      <Terminal text={steps.cast} />
      <p>
        The getter returns 41. Use <code>$COUNTER</code> for later calls.
      </p>
      <aside>
        <code>bytecode</code> runs the constructor. <code>deployedBytecode</code> describes the
        runtime template. If the contract uses immutables, the installed code includes the values
        that its constructor chose.
      </aside>
    </>,
  ),
  topic(
    'Deploy from a Forge script',
    <>
      <p>
        Use <code>vm.getCode</code> to read the same JSON file. Append the ABI-encoded constructor
        arguments without a selector. The helper passes the bytes to <code>CREATE</code>. It returns
        the address or propagates the revert.
      </p>
      {solidity('Artifacts.sol', '    function deploy(', '\n}')}
      <p>
        Import the helper and run the deployment between the two broadcast calls. This script reads
        the counter to check its initial value during simulation.
      </p>
      {solidity('Deploy.s.sol', 'contract DeployCounter', 'abstract contract CounterProxy')}
      <Terminal text={steps.forge} />
      <p>
        This creates a new counter even if you already ran Cast. Open{' '}
        <Link to={filePath('Deploy.s.sol')}>Deploy.s.sol</Link> to see the imports, interfaces, and
        upgrade scripts.
      </p>
    </>,
  ),
  topic(
    'Deploy and initialize a proxy',
    <>
      <p>
        The <Link to={sourcePath('Examples.Upgradeable')}>upgradeable counter</Link> restricts
        changes to its owner. Deploy the first implementation, then pass its address and the encoded
        initializer call to the ERC-1967 proxy constructor. The initializer needs its selector, so
        use <code>abi.encodeCall</code>.
      </p>
      {solidity('Deploy.s.sol', '    function createProxy', '    // These implementations')}
      <p>
        If initialization fails, the proxy creation reverts. The earlier deployment of V1 remains on
        chain. Read the two addresses from the local receipts. Use the implementation ABI at the
        proxy address to increment the count to 1.
      </p>
      <Terminal text={steps.proxy} />
      <p>
        Save both addresses, the chain ID, receipts, artifacts, and source revision before another
        broadcast replaces <code>run-latest.json</code>.
      </p>
    </>,
  ),
  topic(
    'Upgrade an existing proxy',
    <>
      <p>
        For an existing V1 proxy, set <code>PROXY</code> and <code>V1</code> from your deployment
        records. Use the original V1 artifact. The script checks the proxy code, the implementation
        slot, the V1 code including its immutable address, and the owner. It deploys V2 and sends
        one call to the proxy to switch implementations and run the migration.
      </p>
      {solidity('Deploy.s.sol', '    function migrate(', '\n}')}
      <Terminal text={steps.upgrade} />
      <p>
        The count is now 42. The owner and proxy address stay the same. A failed migration rolls
        back the implementation change. The newly deployed V2 still exists at its own address.
      </p>
      <aside>
        Before using another network, choose a signer you control and simulate without{' '}
        <code>--broadcast</code>. Check the chain, addresses, storage layout, and transactions.
        Simulation observes one state. The on-chain owner and version checks still apply when the
        transaction executes.
      </aside>
    </>,
  ),
];
