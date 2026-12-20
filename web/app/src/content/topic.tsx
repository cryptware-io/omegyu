import playground from '../generated/playground.json';
import guide from '../generated/guide.json';
import { listings } from './section';

export { topic } from './section';
export const snippets = { ...playground, ...guide };
export const Listing = listings(snippets);
