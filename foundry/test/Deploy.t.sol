// SPDX-License-Identifier: GPL-3.0-only
pragma solidity ^0.8.24;

import {CounterProxy, ICounter, IOwnedCounter} from "../script/Deploy.s.sol";

contract DeploymentTest is CounterProxy {
    function testConstructor() external {
        ICounter counter = ICounter(deploy("artifacts/Counter.json", abi.encode(uint256(41))));
        require(counter.count() == 41);
        counter.increment();
        require(counter.count() == 42);
    }

    function testUpgradeAndMigrate() external {
        address first = deploy(V1, "");
        address proxy = createProxy(first, address(this));
        checkInstallation(proxy, first, V1);
        IOwnedCounter counter = IOwnedCounter(proxy);
        require(counter.owner() == address(this));
        counter.increment();
        bytes memory init = abi.encodeCall(IOwnedCounter.initialize, (address(this)));
        refused(first, init);
        refused(proxy, init);

        address second = deploy(V2, "");
        // Overflow in the migration rolls back the implementation slot too.
        bytes memory overflow = abi.encodeCall(IOwnedCounter.migrateV2, (type(uint256).max));
        refused(proxy, abi.encodeCall(IOwnedCounter.upgradeToAndCall, (second, overflow)));
        checkInstallation(proxy, first, V1);
        require(counter.count() == 1);
        migrate(proxy, second, 41);
        checkInstallation(proxy, second, V2);
        require(counter.owner() == address(this) && counter.count() == 42);
        refused(proxy, abi.encodeCall(IOwnedCounter.migrateV2, (41)));
        counter.reset();
        require(counter.count() == 0);
    }

    function testOnlyOwnerCanUpgrade() external {
        address first = deploy(V1, "");
        address proxy = createProxy(first, address(42));
        address second = deploy(V2, "");
        refused(proxy, abi.encodeCall(IOwnedCounter.upgradeToAndCall, (second, "")));
        checkInstallation(proxy, first, V1);
    }

    function refused(address target, bytes memory data) private {
        (bool ok,) = target.call(data);
        require(!ok, "expected rejection");
    }
}
