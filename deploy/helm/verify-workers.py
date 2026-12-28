"""Offline identity check for a signed worker-only Helm render. Never submits objects."""
import argparse
import json
from pathlib import Path

import yaml


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), 'duplicate field')
    return result


class Manifest(yaml.SafeLoader):
    def construct_mapping(self, node, deep=False):
        return unique(self.construct_pairs(node, deep=deep))


def same(left, right, field):
    # JSON equality must not conflate booleans with numbers or round large IDs.
    require(json.dumps(left, sort_keys=True) == json.dumps(right, sort_keys=True), field)


def indexed(records, namespace, kind):
    def key(record):
        meta = record['metadata']
        require(record['kind'] == kind and meta['namespace'] == namespace and not meta.get('deletionTimestamp'),
                'wrong kind, namespace or retiring object')
        return meta['name'], record
    return unique([key(record) for record in records])


def verify(receipt, plan, manifest, external):
    for flag in ('groupedManaged', 'reserveWhileCold', 'scalerElection'):
        require(receipt[flag] is True, flag)
    queue = receipt['managedWarmQueue']
    destination = queue['destination']
    placements = queue['rule']['placements']
    same(placements, plan['placements'], 'ordered placements')
    expected = dict(history=destination['ledgerHistory'], pool=destination['pool'],
                    resourceLimits=destination['resourceLimits'], wireHistory=queue['wireHistory'], scope=queue['scope'])
    same({k: plan[k] for k in expected}, expected, 'approved fleet binding')
    namespace = plan['namespace']
    records = indexed(yaml.load_all(manifest, Loader=Manifest), namespace, 'ConfigMap')
    services = None if external is None else indexed(external['items'], namespace, 'Service')
    workers = unique([(w['name'], w) for w in plan['workers']])
    claimants = [p['claimant'] for p in placements]
    require(placements and len(set(claimants)) == len(placements) == len(workers), 'roster size or claimant')
    for placement in placements:
        name, claimant = placement['worker'], placement['claimant']
        worker = workers.pop(name)
        require(worker['claimant'] == claimant and type(worker['baseline']) is bool, 'scaler identity')
        require(type(worker['port']) is int and 1 <= worker['port'] <= 65535, 'approved port')
        labels = {'hydra.io/worker': name, 'hydra.io/claimant': claimant, 'hydra.io/autoscale': 'true'}
        record = records.pop(name + '.managed-worker-bootstrap')
        nested = yaml.load_all(record['data']['workers.yaml'], Loader=Manifest)
        cm, deployment, *rest = nested
        spec = deployment['spec']
        pod = spec['template']['spec']
        volume, = [v for v in pod['volumes'] if v['name'] == 'worker']
        require(cm['immutable'] is True and cm['metadata']['name'] == volume['configMap']['name'], 'config mount')
        indexed([cm], namespace, 'ConfigMap')
        require(name in indexed([deployment], namespace, 'Deployment'), 'worker name')
        config = json.loads(cm['data']['worker.json'], object_pairs_hook=unique)
        pins = expected | dict(claimants=claimants, claimant=claimant, port=worker['port'])
        same({k: config[k] for k in pins}, pins, 'worker binding')
        require(placement['profile'] in [scope['key'] for scope in config['launchScopes']], 'profile')
        require(config['publicationCache']['privateS3Cache'], 'publication')
        same(spec['replicas'], int(worker['baseline']), 'initial replicas')
        same(deployment['metadata']['labels'], labels, 'deployment labels')
        same(deployment['metadata']['annotations'], {'hydra.io/history': queue['wireHistory'],
                                                       'hydra.io/scope': queue['scope']}, 'deployment pins')
        same(spec['selector']['matchLabels'], labels, 'deployment selector')
        same(spec['template']['metadata']['labels'], labels, 'worker labels')
        same(pod['nodeSelector'], {'hydra.io/builder': worker['builderPool']}, 'pool')
        container, = pod['containers']
        same(container['ports'], [dict(name='grpc', containerPort=worker['port'])], 'container port')
        if services is None:
            service, = rest
            require(name in indexed([service], namespace, 'Service'), 'service name')
        else:
            require(not rest, 'external service must not be recreated')
            service = services.pop(name)
        service = service['spec']
        require(service.get('type', 'ClusterIP') == 'ClusterIP' and 'externalName' not in service, 'service type')
        same(service['selector'], labels, 'service selector')
        port, = service['ports']
        require(port['name'] == 'grpc' and port.get('protocol', 'TCP') == 'TCP' and
                port['appProtocol'] == 'kubernetes.io/h2c' and port['targetPort'] in ('grpc', worker['port']),
                'service routing')
        same(port['port'], worker['port'], 'service port')
    require(not records and not workers and not services, 'unexpected records')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('receipt', type=Path)
    cli.add_argument('plan', type=Path)
    cli.add_argument('render', type=Path)
    cli.add_argument('--services', type=Path, help='JSON List of existing worker Services only')
    args = cli.parse_args()

    def load(path):
        return json.loads(path.read_bytes(), object_pairs_hook=unique)

    try:
        verify(load(args.receipt), load(args.plan), args.render.read_bytes(), args.services and load(args.services))
    except (KeyError, TypeError, ValueError, AttributeError, yaml.YAMLError):
        cli.error('worker bootstrap does not match the protected receipt, plan or Services')
